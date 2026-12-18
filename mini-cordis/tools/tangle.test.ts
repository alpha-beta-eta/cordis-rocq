import assert from 'node:assert/strict'
import { mkdtempSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { test } from 'node:test'

import { tangleDocuments, type SourceDocument } from './tangle.ts'

function doc(content: string, filename = 'test.md'): SourceDocument {
  return { filename, content }
}

test('只 tangle 带指令的代码块，同一目标文件按出现顺序拼接', () => {
  const files = tangleDocuments([
    doc(`# 示例

\`\`\`ts
const ignored = true
\`\`\`

<!-- tangle: out/runtime.ts -->
\`\`\`ts
export const a = 1
\`\`\`

说明文字。

<!-- tangle: out/runtime.ts -->
\`\`\`ts
export const b = 2
\`\`\`
`),
  ])

  assert.deepEqual([...files.keys()], ['out/runtime.ts'])
  assert.equal(files.get('out/runtime.ts'), 'export const a = 1\n\nexport const b = 2\n')
})

test('命名片段可以嵌套引用，并保留引用处的缩进', () => {
  const files = tangleDocuments([
    doc(`<!-- tangle-chunk: body -->
\`\`\`ts
const value = 1
return value
\`\`\`

<!-- tangle-chunk: nested -->
\`\`\`ts
function run() {
  <<body>>
}
\`\`\`

<!-- tangle: out/example.ts -->
\`\`\`ts
<<nested>>
\`\`\`
`),
  ])

  assert.equal(
    files.get('out/example.ts'),
    'function run() {\n  const value = 1\n  return value\n}\n',
  )
})

test('缺失片段、循环引用和逃出根目录的目标都会报错', () => {
  assert.throws(
    () =>
      tangleDocuments([
        doc(`<!-- tangle: out/a.ts -->
\`\`\`ts
<<missing>>
\`\`\`
`),
      ]),
    /unknown chunk <<missing>>/,
  )

  assert.throws(
    () =>
      tangleDocuments([
        doc(`<!-- tangle-chunk: loop -->
\`\`\`ts
<<loop>>
\`\`\`

<!-- tangle: out/a.ts -->
\`\`\`ts
<<loop>>
\`\`\`
`),
      ]),
    /circular chunk reference/,
  )

  assert.throws(
    () =>
      tangleDocuments([
        doc(`<!-- tangle: ../escape.ts -->
\`\`\`ts
export const x = 1
\`\`\`
`),
      ]),
    /must not escape/,
  )
})

test('指令后面不是代码块会报错', () => {
  assert.throws(
    () => tangleDocuments([doc('<!-- tangle: out/a.ts -->\n正文\n')]),
    /must be followed by a fenced code block/,
  )
})

test('同一片段的普通代码块里的伪指令不会被当作真实指令', () => {
  const files = tangleDocuments([
    doc(`\`\`\`md
<!-- tangle: fake.ts -->
\`\`\`

<!-- tangle: real.ts -->
\`\`\`ts
export const real = true
\`\`\`
`),
  ])

  assert.deepEqual([...files.keys()], ['real.ts'])
})

test('tangle-assemble 按清单跨文档组装命名片段', () => {
  const files = tangleDocuments([
    doc(`<!-- tangle-assemble: out/app.ts <<open>> <<run>> <<close>> -->

<!-- tangle-chunk: open -->
\`\`\`ts
export function run() {
\`\`\`
`, 'first.md'),
    doc(`<!-- tangle-chunk: run -->
\`\`\`ts
  return 1
\`\`\`

<!-- tangle-chunk: close -->
\`\`\`ts
}
\`\`\`
`, 'second.md'),
  ])

  assert.equal(files.get('out/app.ts'), 'export function run() {\n\n  return 1\n\n}\n')
})

test('tangle-assemble 引用缺失片段会报错', () => {
  assert.throws(
    () => tangleDocuments([doc('<!-- tangle-assemble: out/a.ts <<missing>> -->')]),
    /unknown chunk <<missing>>/,
  )
})

test('CLI 写入文件，并可用 --check 发现文档与生成文件漂移', async () => {
  const root = mkdtempSync(join(tmpdir(), 'mini-cordis-tangle-'))
  const input = join(root, 'article.md')
  writeFileSync(
    input,
    `<!-- tangle: generated.ts -->\n\`\`\`ts\nexport const x = 1\n\`\`\`\n`,
  )

  const { execFileSync } = await import('node:child_process')
  const { fileURLToPath } = await import('node:url')
  const tool = fileURLToPath(new URL('./tangle.ts', import.meta.url))
  execFileSync(process.execPath, [tool, '--root', root, input])
  const { readFileSync } = await import('node:fs')
  assert.equal(readFileSync(join(root, 'generated.ts'), 'utf8'), 'export const x = 1\n')

  execFileSync(process.execPath, [tool, '--check', '--root', root, input])
  writeFileSync(join(root, 'generated.ts'), 'stale\n')
  assert.throws(() => {
    execFileSync(process.execPath, [tool, '--check', '--root', root, input], { stdio: 'pipe' })
  })
})
