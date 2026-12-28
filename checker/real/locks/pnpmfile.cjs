// run.sh 把它放进一次性的 profile (.pnpmfile.cjs): 间接依赖按 plugins.json 取版本, 不随 npm 上的新版变.
// 清单里没有的包照常解析.
const pins = require(process.env.CHECK_REAL_PINS).packages
module.exports = { hooks: { readPackage(pkg) {
  const p = pins[`${pkg.name}@${pkg.version}`]
  if (p) for (const field of ['dependencies', 'optionalDependencies']) {
    for (const n of Object.keys(pkg[field] ?? {})) if (p.deps[n]) pkg[field][n] = p.deps[n]
  }
  return pkg
} } }
