// dsh 宿主进程的 SES 预加载 (edsl/PROTOTYPE.md 10.54): 宿主的任何模块加载之前 lockdown 整个 realm.
// 选项与 edsl/test/ses/lockdown.cjs 相同; SES_DIR 指向装了 ses 的目录. SES_TAMING=default 时全用 SES 的默认值.
// SES_EVAL 给 evalTaming (默认 safe-eval): cordis-plugin-loader 用 new Function 写了 with 语句求 YAML 的 !!js 表达式,
// safe-eval 下这一句在模块加载时就是 SyntaxError, 宿主起不来; unsafe-eval 保留原来的 eval 与 Function.
"use strict";
const dir = process.env.SES_DIR;
require(dir ? require.resolve("ses", { paths: [dir] }) : "ses");
lockdown(process.env.SES_TAMING === "default" ? {} : {
  errorTaming: "unsafe",
  stackFiltering: "verbose",
  overrideTaming: process.env.SES_OVERRIDE || "moderate",
  evalTaming: process.env.SES_EVAL || "safe-eval",
  consoleTaming: "unsafe",
  domainTaming: "unsafe",
  errorTrapping: "none",
  unhandledRejectionTrapping: "none",
});
