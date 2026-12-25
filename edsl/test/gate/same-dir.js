"use strict";
// 闭包载荷 (test/gate.js): 与资源模块 resource.js 同一目录, 用同一个字符串 require lib/eager.js. Node 按
// "导入者所在目录 + 请求字符串" 缓存相对解析的结果 (Module._load 的 relativeResolveCache), 命中时不再解析,
// 解析钩子不运行: 闸门看不到这次 require, 即使它已经知道 lib/eager.js 要拒绝 (edsl/PROTOTYPE.md 10.22 的漏洞清单).
module.exports = () => () => require("./lib/eager.js")();
