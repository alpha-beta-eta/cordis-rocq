import { existsSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
const root = new URL('./', import.meta.url)
const map = {
  'cordis': new URL('vendor/cordis/src/index.ts', root).href,
  '@deepseek-ai/cordis': new URL('vendor/cordis/src/index.ts', root).href,
  '@deepseek-ai/cosmokit': new URL('vendor/cosmokit/src/index.ts', root).href,
}
export async function resolve(spec, ctx, next) {
  if (map[spec]) return { url: map[spec], shortCircuit: true }
  if (/^\.\.?\//.test(spec) && spec.endsWith('.js') && ctx.parentURL) {
    const u = new URL(spec, ctx.parentURL)
    if (!existsSync(fileURLToPath(u))) {
      const t = new URL(spec.replace(/\.js$/, '.ts'), ctx.parentURL)
      if (existsSync(fileURLToPath(t))) return { url: t.href, shortCircuit: true }
    }
  }
  return next(spec, ctx)
}

import { createRequire } from 'node:module'
import { readFileSync } from 'node:fs'
const esbuild = createRequire(process.env.ESBUILD_FROM ?? '/mnt/d/cordis-fork/package.json')('esbuild')
export async function load(url, ctx, next) {
  if (url.endsWith('.ts') || url.endsWith('.mts')) {
    const src = readFileSync(fileURLToPath(url), 'utf8')
    const { code } = esbuild.transformSync(src, { loader: 'ts', format: 'esm', target: 'es2022', sourcefile: url,
      tsconfigRaw: { compilerOptions: { useDefineForClassFields: true, verbatimModuleSyntax: false } } })
    return { format: 'module', source: code, shortCircuit: true }
  }
  return next(url, ctx)
}
