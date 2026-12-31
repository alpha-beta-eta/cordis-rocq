// Positional tangler: expand code blocks in articles/*.md into files under src/, scenarios/, and test/.
// See the "Literate Programming" section of README for syntax and rules. Run: node tools/tangle.ts

import {
  existsSync,
  lstatSync,
  mkdirSync,
  readFileSync,
  readdirSync,
  realpathSync,
  renameSync,
  rmdirSync,
  rmSync,
  writeFileSync,
} from 'node:fs';
import { dirname, isAbsolute, join, relative, resolve, sep } from 'node:path';
import { fileURLToPath } from 'node:url';

interface Definition {
  name: string;
  lines: string[];
  location: string;
  used: boolean;
}

type Mode = 'define' | 'redefine' | 'append';

// Avoid import.meta.dirname: Deno types it as string | undefined. resolve drops the trailing /.
const root = resolve(fileURLToPath(new URL('..', import.meta.url)));
const articlesDir = join(root, 'articles');
const manifestPath = join(root, '.tangle-manifest.json');

const errors: string[] = [];
const definitions: Definition[] = [];
const chunks = new Map<string, Definition[]>();
const outputs = new Map<string, string[]>();

// Fences follow CommonMark: open with at least three backticks or tildes; close with the same character and at least the same length.
// This keeps four-backtick syntax examples from being closed early by inner triple backticks.
// Fences may be indented by up to three spaces; four or more spaces is an indented code block, not a fence.
const FENCE = /^( {0,3})(`{3,}|~{3,})(.*)$/;
const FENCE_ONLY = /^ {0,3}(`{3,}|~{3,})[ \t]*$/;
const ATTRIBUTES = /^\s*\{([^}]*)\}\s*$/;
const REFERENCE = /^(\s*)<<\s*([^<>]+?)\s*>>\s*$/;

// Only generated source directories may be written or cleaned; reject all other paths.
const OUTPUT_DIRS = new Set(['src', 'scenarios', 'test']);

function checkOutputPath(path: string): string | null {
  const inside = relative(root, resolve(root, path));
  if (inside === '' || isAbsolute(inside)) return null;
  const [top, ...rest] = inside.split(sep);
  if (!OUTPUT_DIRS.has(top) || rest.length === 0 || rest.includes('..')) return null;
  return inside;
}

function isClosingFence(line: string, marker: string): boolean {
  const match = FENCE_ONLY.exec(line);
  return match !== null && match[1][0] === marker[0] && match[1].length >= marker.length;
}

function parseAttributes(text: string) {
  const classes = new Set<string>();
  let name: string | null = null;
  let file: string | null = null;
  for (const token of text.trim().split(/\s+/)) {
    if (token.startsWith('.')) classes.add(token.slice(1));
    else if (token.startsWith('#')) name = token.slice(1);
    else if (token.startsWith('file=')) file = token.slice('file='.length);
  }
  return { classes, name, file };
}

function expand(lines: string[], location: string, stack: string[]): string[] {
  const out: string[] = [];
  for (const line of lines) {
    const match = REFERENCE.exec(line);
    if (!match) {
      out.push(line);
      continue;
    }
    const [, indent, name] = match;
    if (stack.includes(name)) {
      errors.push(`${location}: circular reference <<${[...stack, name].join('>> -> <<')}>>`);
      continue;
    }
    const parts = chunks.get(name);
    if (!parts) {
      errors.push(`${location}: fragment <<${name}>> is not defined before this point`);
      continue;
    }
    parts.forEach((part, index) => {
      if (index > 0) out.push('');
      part.used = true;
      for (const expanded of expand(part.lines, part.location, [...stack, name])) {
        out.push(expanded === '' ? '' : indent + expanded);
      }
    });
  }
  return out;
}

function define(name: string, mode: Mode, lines: string[], location: string): void {
  const existing = chunks.get(name);
  if (mode === 'define' && existing) {
    errors.push(
      `${location}: fragment #${name} is already defined at ${existing[0].location}; use .redefine to replace or .append to append`,
    );
    return;
  }
  if (mode !== 'define' && !existing) {
    errors.push(`${location}: .${mode} used on fragment #${name}, which was not defined before`);
    return;
  }
  const definition: Definition = { name, lines, location, used: false };
  definitions.push(definition);
  chunks.set(name, mode === 'append' ? [...existing!, definition] : [definition]);
}

function emit(path: string, lines: string[], location: string): void {
  const inside = checkOutputPath(path);
  if (!inside) {
    errors.push(`${location}: output path ${path} must be under src/, scenarios/, or test/`);
    return;
  }
  const previous = outputs.get(inside);
  outputs.set(inside, previous ? [...previous, ...lines] : lines);
}

// Before writing or deleting, ensure the path resolves through symlinks to its own output directory (src/, scenarios/, test/)
// and that the target itself is not a symlink (writeFileSync would follow it elsewhere).
const realRoot = realpathSync(root);

// Returns undefined when the path does not exist. A non-directory parent (ENOTDIR) also counts as missing; callers report the conflict.
function lstatIfExists(path: string) {
  try {
    return lstatSync(path);
  } catch (error) {
    const code = (error as { code?: string }).code;
    if (code === 'ENOENT' || code === 'ENOTDIR') return undefined;
    throw error;
  }
}

function staysInOutputDir(path: string): boolean {
  const target = join(root, path);
  const top = path.split(sep)[0];
  if (lstatIfExists(target)?.isSymbolicLink()) return false;
  // Walk up with lstat to the nearest existing component: a dangling symlink counts as existing, and a failed realpath is rejected.
  let existing = target;
  while (existing !== root && !lstatIfExists(existing)) existing = dirname(existing);
  if (existing === root) return true;
  let real: string;
  try {
    real = relative(join(realRoot, top), realpathSync(existing));
  } catch {
    return false;
  }
  return real === '' || (!real.startsWith(`..${sep}`) && real !== '..' && !isAbsolute(real));
}

function processArticle(file: string): void {
  const lines = readFileSync(join(articlesDir, file), 'utf8').split(/\r?\n/);
  for (let index = 0; index < lines.length; index++) {
    const fence = FENCE.exec(lines[index]);
    if (!fence) continue;
    const [, indent, marker, info] = fence;
    // CommonMark: a backtick fence info string cannot contain backticks, e.g. a single-line ```code``` is not a fence.
    if (marker[0] === '`' && info.includes('`')) continue;

    const start = index + 1;
    const body: string[] = [];
    index++;
    while (index < lines.length && !isClosingFence(lines[index], marker)) body.push(lines[index++]);
    if (index >= lines.length) {
      errors.push(`${file}:${start}: unterminated code block`);
      return;
    }

    const attributes = ATTRIBUTES.exec(info);
    if (!attributes) continue;
    const location = `${file}:${start}`;
    const { classes, name, file: path } = parseAttributes(attributes[1]);
    if (!name && !path) continue;
    if (indent !== '') {
      errors.push(`${location}: a #name or file= block must start at column 0; indented fences are not expanded`);
      continue;
    }
    if (!classes.has('ts')) {
      errors.push(`${location}: a #name or file= block must have the .ts class`);
    } else if (path && name) {
      errors.push(`${location}: a code block cannot have both file= and #name`);
    } else if (path) {
      emit(path, expand(body, location, []), location);
    } else if (name) {
      const mode: Mode = classes.has('redefine')
        ? 'redefine'
        : classes.has('append')
          ? 'append'
          : 'define';
      if (classes.has('redefine') && classes.has('append')) {
        errors.push(`${location}: .redefine and .append cannot be used together`);
      } else {
        define(name, mode, body, location);
      }
    }
  }
}

// Process in natural numeric order: expansion depends on article order, so 9-x.md must come before 13-y.md.
// Skip dotfiles (such as Emacs's .#x.md lock files) and entries that are not regular files.
const articles = readdirSync(articlesDir, { withFileTypes: true })
  .filter((entry) => entry.isFile() && entry.name.endsWith('.md') && !entry.name.startsWith('.'))
  .map((entry) => entry.name)
  .sort((a, b) => a.localeCompare(b, 'en', { numeric: true }));
for (const file of articles) {
  processArticle(file);
}

for (const definition of definitions) {
  if (!definition.used) {
    errors.push(
      `${definition.location}: fragment #${definition.name} is defined here but never used by any output file`,
    );
  }
}

if (errors.length) {
  for (const error of errors) console.error(`tangle: ${error}`);
  process.exit(1);
}

// Validate filesystem-level issues before writing, so a failure cannot leave a half-written tree:
// output paths cannot be ancestors of each other; existing targets must be regular files and parents must be directories.
for (const path of outputs.keys()) {
  if (!staysInOutputDir(path)) {
    errors.push(`output path  is a symlink or resolves through a symlink outside its output directory; refusing`);
    continue;
  }
  const parts = path.split(sep);
  for (let depth = 1; depth < parts.length; depth++) {
    const ancestor = parts.slice(0, depth).join(sep);
    if (outputs.has(ancestor))
      errors.push(`output path  conflicts with : both are output files`);
    const stat = lstatIfExists(join(root, ancestor));
    if (stat && !stat.isDirectory())
      errors.push(`parent  of output path  exists and is not a directory`);
  }
  const stat = lstatIfExists(join(root, path));
  if (stat && !stat.isFile()) errors.push(`output path  already exists and is not a regular file`);
}
if (errors.length) {
  for (const error of errors) console.error(`tangle: ${error}`);
  process.exit(1);
}

// Write to a temporary file in the same directory and rename it, so no file is left half-written.
function writeAtomically(target: string, content: string): void {
  const temporary = `${target}.tangle-tmp`;
  writeFileSync(temporary, content);
  renameSync(temporary, target);
}

let written = 0;
for (const [path, lines] of outputs) {
  const target = join(root, path);
  const content = lines.join('\n') + '\n';
  if (existsSync(target) && readFileSync(target, 'utf8') === content) continue;
  mkdirSync(dirname(target), { recursive: true });
  writeAtomically(target, content);
  written++;
}

// Clean up stale files only after all outputs are written; then remove subdirectories left empty, keeping src/ etc. themselves.
function removeEmptyParents(path: string): void {
  const parts = path.split(sep);
  for (let depth = parts.length - 1; depth > 1; depth--) {
    const dir = join(root, ...parts.slice(0, depth));
    if (readdirSync(dir).length > 0) return;
    rmdirSync(dir);
  }
}

let manifest: unknown = [];
try {
  if (existsSync(manifestPath)) manifest = JSON.parse(readFileSync(manifestPath, 'utf8'));
} catch {
  console.error(`tangle: cannot parse ${relative(root, manifestPath)}; skipping stale-file cleanup this run`);
}
for (const stale of Array.isArray(manifest) ? manifest : []) {
  if (typeof stale !== 'string') continue;
  const inside = checkOutputPath(stale);
  if (inside && outputs.has(inside)) continue;
  if (!inside || !staysInOutputDir(inside)) {
    console.error(`tangle: skipping invalid path in manifest ${String(stale)}`);
    continue;
  }
  const stat = lstatIfExists(join(root, inside));
  if (!stat) continue;
  if (!stat.isFile()) {
    console.error(`tangle: manifest entry ${inside} is not a regular file; skipping`);
    continue;
  }
  rmSync(join(root, inside));
  removeEmptyParents(inside);
}

writeAtomically(manifestPath, JSON.stringify([...outputs.keys()].sort(), null, 2) + '\n');
console.log(`tangle: ${outputs.size} files, updated ${written}`);
