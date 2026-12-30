// 按位置展开的 tangler：把 articles/*.md 里的代码块写成 src/、scenarios/、test/ 下的源码。
// 语法与规则见 README 的“文学编程”一节。运行：node tools/tangle.ts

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

// 不用 import.meta.dirname：Deno 把它定为 string | undefined。resolve 去掉末尾的 /。
const root = resolve(fileURLToPath(new URL('..', import.meta.url)));
const articlesDir = join(root, 'articles');
const manifestPath = join(root, '.tangle-manifest.json');

const errors: string[] = [];
const definitions: Definition[] = [];
const chunks = new Map<string, Definition[]>();
const outputs = new Map<string, string[]>();

// 围栏按 CommonMark 的规则匹配：开头是至少三个 ` 或 ~，结尾必须是同一种字符、长度不少于开头。
// 这样四个反引号包住的语法示例不会被里面的三个反引号提前关闭。
// 围栏最多缩进三个空格；缩进四个及以上是缩进代码块，不是围栏。
const FENCE = /^( {0,3})(`{3,}|~{3,})(.*)$/;
const FENCE_ONLY = /^ {0,3}(`{3,}|~{3,})[ \t]*$/;
const ATTRIBUTES = /^\s*\{([^}]*)\}\s*$/;
const REFERENCE = /^(\s*)<<\s*([^<>]+?)\s*>>\s*$/;

// 只有生成的源码目录可以写出或清理，其余路径一律拒绝。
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
      errors.push(`${location}: 循环引用 <<${[...stack, name].join('>> -> <<')}>>`);
      continue;
    }
    const parts = chunks.get(name);
    if (!parts) {
      errors.push(`${location}: 引用了此处之前尚未定义的片段 <<${name}>>`);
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
      `${location}: 片段 #${name} 已在 ${existing[0].location} 定义；改写请加 .redefine，追加请加 .append`,
    );
    return;
  }
  if (mode !== 'define' && !existing) {
    errors.push(`${location}: .${mode} 的片段 #${name} 此前没有定义`);
    return;
  }
  const definition: Definition = { name, lines, location, used: false };
  definitions.push(definition);
  chunks.set(name, mode === 'append' ? [...existing!, definition] : [definition]);
}

function emit(path: string, lines: string[], location: string): void {
  const inside = checkOutputPath(path);
  if (!inside) {
    errors.push(`${location}: 输出路径 ${path} 必须位于 src/、scenarios/ 或 test/ 之下`);
    return;
  }
  const previous = outputs.get(inside);
  outputs.set(inside, previous ? [...previous, ...lines] : lines);
}

// 写入或删除前确认路径经符号链接解析后仍在它自己的输出目录（src/、scenarios/、test/）里，
// 且目标本身不是符号链接（writeFileSync 会跟随它写到别处）。
const realRoot = realpathSync(root);

// 不存在时返回 undefined。上级是普通文件（ENOTDIR）也算不存在，由调用方另行报告冲突。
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
  // 用 lstat 找最近一个存在的路径成分：悬空的符号链接也算存在，realpath 失败即拒绝。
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
    // CommonMark：反引号围栏的 info 里不能再有反引号，例如单行的 ```code``` 不是围栏。
    if (marker[0] === '`' && info.includes('`')) continue;

    const start = index + 1;
    const body: string[] = [];
    index++;
    while (index < lines.length && !isClosingFence(lines[index], marker)) body.push(lines[index++]);
    if (index >= lines.length) {
      errors.push(`${file}:${start}: 代码块没有闭合`);
      return;
    }

    const attributes = ATTRIBUTES.exec(info);
    if (!attributes) continue;
    const location = `${file}:${start}`;
    const { classes, name, file: path } = parseAttributes(attributes[1]);
    if (!name && !path) continue;
    if (indent !== '') {
      errors.push(`${location}: 带 #名字 或 file= 的代码块必须顶格书写，缩进的围栏不会被展开`);
      continue;
    }
    if (!classes.has('ts')) {
      errors.push(`${location}: 带 #名字 或 file= 的代码块必须标 .ts`);
    } else if (path && name) {
      errors.push(`${location}: 一个代码块不能同时带 file= 和 #名字`);
    } else if (path) {
      emit(path, expand(body, location, []), location);
    } else if (name) {
      const mode: Mode = classes.has('redefine')
        ? 'redefine'
        : classes.has('append')
          ? 'append'
          : 'define';
      if (classes.has('redefine') && classes.has('append')) {
        errors.push(`${location}: .redefine 和 .append 不能同时使用`);
      } else {
        define(name, mode, body, location);
      }
    }
  }
}

// 按数字自然序处理：展开依赖文章的先后，9-x.md 必须排在 13-y.md 之前。
// 跳过点文件（如 Emacs 的 .#x.md 锁文件）和不是普通文件的条目。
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
      `${definition.location}: 片段 #${definition.name} 的这份定义没有被任何输出文件用到`,
    );
  }
}

if (errors.length) {
  for (const error of errors) console.error(`tangle: ${error}`);
  process.exit(1);
}

// 写入前把文件系统层面的问题也查完，避免写到一半才失败：
// 输出路径之间不能一个是另一个的上级目录；已存在的目标必须是普通文件，上级必须是目录。
for (const path of outputs.keys()) {
  if (!staysInOutputDir(path)) {
    errors.push(`输出路径 ${path} 是符号链接，或经符号链接指向它所在输出目录之外，已拒绝`);
    continue;
  }
  const parts = path.split(sep);
  for (let depth = 1; depth < parts.length; depth++) {
    const ancestor = parts.slice(0, depth).join(sep);
    if (outputs.has(ancestor))
      errors.push(`输出路径 ${path} 与 ${ancestor} 冲突：后者也是输出文件`);
    const stat = lstatIfExists(join(root, ancestor));
    if (stat && !stat.isDirectory())
      errors.push(`输出路径 ${path} 的上级 ${ancestor} 已存在且不是目录`);
  }
  const stat = lstatIfExists(join(root, path));
  if (stat && !stat.isFile()) errors.push(`输出路径 ${path} 已存在且不是普通文件`);
}
if (errors.length) {
  for (const error of errors) console.error(`tangle: ${error}`);
  process.exit(1);
}

// 先写到同目录的临时文件再改名，单个文件不会出现写了一半的内容。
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

// 新文件全部写完后才清理旧文件；删掉文件后顺带删除因此变空的目录，但保留 src/ 等输出目录本身。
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
  console.error(`tangle: ${relative(root, manifestPath)} 无法解析，本次不清理旧文件`);
}
for (const stale of Array.isArray(manifest) ? manifest : []) {
  if (typeof stale !== 'string') continue;
  const inside = checkOutputPath(stale);
  if (inside && outputs.has(inside)) continue;
  if (!inside || !staysInOutputDir(inside)) {
    console.error(`tangle: 跳过清单中不合法的路径 ${String(stale)}`);
    continue;
  }
  const stat = lstatIfExists(join(root, inside));
  if (!stat) continue;
  if (!stat.isFile()) {
    console.error(`tangle: 清单中的 ${inside} 不是普通文件，跳过`);
    continue;
  }
  rmSync(join(root, inside));
  removeEmptyParents(inside);
}

writeAtomically(manifestPath, JSON.stringify([...outputs.keys()].sort(), null, 2) + '\n');
console.log(`tangle: ${outputs.size} 个文件，更新 ${written} 个`);
