import { mkdirSync, readFileSync, writeFileSync, existsSync } from 'node:fs'
import { dirname, isAbsolute, resolve, sep } from 'node:path'
import { pathToFileURL } from 'node:url'

export interface SourceDocument {
  filename: string
  content: string
}

interface PendingDirective {
  kind: 'file' | 'chunk'
  value: string
  filename: string
  line: number
}

interface ParsedBlock {
  kind: 'file' | 'chunk'
  target: string
  lines: string[]
  filename: string
  line: number
}

interface AssemblyDirective {
  target: string
  names: string[]
  filename: string
  line: number
}

interface ParsedDocument {
  blocks: ParsedBlock[]
  assemblies: AssemblyDirective[]
}

const DIRECTIVE = /^\s*<!--\s*tangle:\s*(.+?)\s*-->\s*$/
const CHUNK_DIRECTIVE = /^\s*<!--\s*tangle-chunk:\s*(.+?)\s*-->\s*$/
const ASSEMBLE_DIRECTIVE = /^\s*<!--\s*tangle-assemble:\s*(\S+)\s+(.+?)\s*-->\s*$/
const REFERENCE = /^(\s*)<<(.+?)>>\s*$/
const FENCE_OPEN = /^ {0,3}(`{3,}|~{3,})(.*)$/

function isFenceClose(line: string, char: string, length: number): boolean {
  const trimmed = line.trim()
  if (trimmed.length < length) return false
  for (const current of trimmed) {
    if (current !== char) return false
  }
  return true
}

function parseDocument(doc: SourceDocument): ParsedDocument {
  const lines = doc.content.split(/\r?\n/)
  const blocks: ParsedBlock[] = []
  const assemblies: AssemblyDirective[] = []
  let pending: PendingDirective | null = null
  let index = 0

  while (index < lines.length) {
    const line = lines[index]

    if (pending === null) {
      const assembleMatch = ASSEMBLE_DIRECTIVE.exec(line)
      if (assembleMatch) {
        const names = [...assembleMatch[2].matchAll(/<<([^>]+)>>/g)].map((match) => match[1])
        if (names.length === 0) {
          throw new Error(`${doc.filename}:${index + 1}: tangle-assemble needs chunk references`)
        }
        assemblies.push({
          target: assembleMatch[1],
          names,
          filename: doc.filename,
          line: index + 1,
        })
        index += 1
        continue
      }
      const fileMatch = DIRECTIVE.exec(line)
      if (fileMatch) {
        pending = { kind: 'file', value: fileMatch[1].trim(), filename: doc.filename, line: index + 1 }
        index += 1
        continue
      }
      const chunkMatch = CHUNK_DIRECTIVE.exec(line)
      if (chunkMatch) {
        pending = { kind: 'chunk', value: chunkMatch[1].trim(), filename: doc.filename, line: index + 1 }
        index += 1
        continue
      }
      if (FENCE_OPEN.test(line)) {
        const open = FENCE_OPEN.exec(line)!
        index += 1
        while (index < lines.length && !isFenceClose(lines[index], open[1][0], open[1].length)) {
          index += 1
        }
        index += 1
        continue
      }
      index += 1
      continue
    }

    if (line.trim() === '') {
      index += 1
      continue
    }

    const open = FENCE_OPEN.exec(line)
    if (!open) {
      throw new Error(
        `${pending.filename}:${pending.line}: tangle directive must be followed by a fenced code block`,
      )
    }

    const char = open[1][0]
    const length = open[1].length
    const content: string[] = []
    const blockLine = pending.line
    const blockKind = pending.kind
    const blockTarget = pending.value
    pending = null
    index += 1
    while (index < lines.length && !isFenceClose(lines[index], char, length)) {
      content.push(lines[index])
      index += 1
    }
    if (index >= lines.length) {
      throw new Error(`${doc.filename}:${blockLine}: unterminated code block`)
    }
    index += 1
    blocks.push({ kind: blockKind, target: blockTarget, lines: content, filename: doc.filename, line: blockLine })
  }

  if (pending) {
    throw new Error(`${pending.filename}:${pending.line}: tangle directive has no code block`)
  }

  return { blocks, assemblies }
}

function expandReferences(
  lines: string[],
  chunks: Map<string, ParsedBlock>,
  stack: string[],
  where: string,
): string[] {
  const result: string[] = []
  for (const line of lines) {
    const match = REFERENCE.exec(line)
    if (!match) {
      result.push(line)
      continue
    }
    const [, indent, name] = match
    if (stack.includes(name)) {
      throw new Error(`${where}: circular chunk reference <<${name}>>`)
    }
    const chunk = chunks.get(name)
    if (!chunk) {
      throw new Error(`${where}: unknown chunk <<${name}>>`)
    }
    const expanded = expandReferences(
      chunk.lines,
      chunks,
      [...stack, name],
      `${chunk.filename}:${chunk.line}`,
    )
    for (const chunkLine of expanded) {
      result.push(indent + chunkLine)
    }
  }
  return result
}

function resolveTarget(target: string): string {
  if (!target) throw new Error('tangle target must not be empty')
  if (isAbsolute(target)) throw new Error(`tangle target must be relative: ${target}`)
  const normalized = target.split(sep).join('/')
  if (normalized.split('/').includes('..')) {
    throw new Error(`tangle target must not escape the root: ${target}`)
  }
  return normalized
}

export function tangleDocuments(documents: SourceDocument[]): Map<string, string> {
  const parsed = documents.map(parseDocument)
  const chunks = new Map<string, ParsedBlock>()
  const parts = new Map<string, string[]>()

  for (const document of parsed) {
    for (const block of document.blocks) {
      if (block.kind === 'chunk') {
        if (chunks.has(block.target)) {
          const previous = chunks.get(block.target)!
          throw new Error(
            `${block.filename}:${block.line}: duplicate chunk <<${block.target}>> (first defined at ${previous.filename}:${previous.line})`,
          )
        }
        chunks.set(block.target, block)
        continue
      }
      const target = resolveTarget(block.target)
      const expanded = expandReferences(
        block.lines,
        chunks,
        [],
        `${block.filename}:${block.line}`,
      )
      const piece = expanded.join('\n')
      const existing = parts.get(target)
      if (existing) existing.push(piece)
      else parts.set(target, [piece])
    }
  }

  const files = new Map<string, string>()
  for (const [target, pieces] of parts) {
    files.set(target, pieces.join('\n\n') + '\n')
  }

  for (const document of parsed) {
    for (const assembly of document.assemblies) {
      const target = resolveTarget(assembly.target)
      if (files.has(target)) {
        throw new Error(`${assembly.filename}:${assembly.line}: target already written: ${target}`)
      }
      const pieces = assembly.names.map((name) => {
        const chunk = chunks.get(name)
        if (!chunk) {
          throw new Error(
            `${assembly.filename}:${assembly.line}: unknown chunk <<${name}>>`,
          )
        }
        return expandReferences(
          chunk.lines,
          chunks,
          [name],
          `${chunk.filename}:${chunk.line}`,
        ).join('\n')
      })
      files.set(target, pieces.join('\n\n') + '\n')
    }
  }

  return files
}

interface CliOptions {
  check: boolean
  root: string
  inputs: string[]
}

function usage(): string {
  return `Usage: node tools/tangle.ts [--check] [--root <dir>] <markdown-file...>`
}

function parseArgs(argv: string[]): CliOptions {
  let check = false
  let root = process.cwd()
  const inputs: string[] = []
  for (let index = 0; index < argv.length; index++) {
    const arg = argv[index]
    if (arg === '--check') {
      check = true
    } else if (arg === '--root') {
      const value = argv[++index]
      if (!value) throw new Error('--root requires a directory')
      root = resolve(value)
    } else if (arg === '--help' || arg === '-h') {
      process.stdout.write(usage() + '\n')
      process.exit(0)
    } else if (arg.startsWith('-')) {
      throw new Error(`unknown option: ${arg}`)
    } else {
      inputs.push(arg)
    }
  }
  if (inputs.length === 0) throw new Error('no input Markdown files')
  return { check, root, inputs }
}

function main(argv: string[]): number {
  const options = parseArgs(argv)
  const documents = options.inputs.map((input) => ({
    filename: input,
    content: readFileSync(input, 'utf8'),
  }))
  const files = tangleDocuments(documents)
  let mismatches = 0

  for (const [target, content] of files) {
    const output = resolve(options.root, target)
    if (options.check) {
      const existing = existsSync(output) ? readFileSync(output, 'utf8') : null
      if (existing !== content) {
        process.stderr.write(`out of date: ${target}\n`)
        mismatches += 1
      }
    } else {
      mkdirSync(dirname(output), { recursive: true })
      writeFileSync(output, content)
      process.stdout.write(`tangled: ${target}\n`)
    }
  }

  if (mismatches > 0) {
    process.stderr.write(`${mismatches} file(s) out of date\n`)
    return 1
  }
  if (options.check) process.stdout.write(`up to date: ${files.size} file(s)\n`)
  return 0
}

const isEntry = process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href
if (isEntry) {
  try {
    process.exitCode = main(process.argv.slice(2))
  } catch (error) {
    process.stderr.write(`tangle: ${error instanceof Error ? error.message : String(error)}\n`)
    process.exitCode = 1
  }
}
