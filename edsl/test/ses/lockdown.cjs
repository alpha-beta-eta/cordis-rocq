// SES 兼容性试验的预加载 (docs/research/isolation.md 课题 2 第 1 步): 先 lockdown 整个 realm, 再跑原样的测试.
// SES_DIR 指向装了 ses 的目录 (其下有 node_modules/ses); 不设时按普通的 require 查找.
"use strict";
const dir = process.env.SES_DIR;
require(dir ? require.resolve("ses", { paths: [dir] }) : "ses");
lockdown({
  errorTaming: "unsafe",       // 保留 error.stack (Cordis 会改写它)
  stackFiltering: "verbose",
  overrideTaming: process.env.SES_OVERRIDE || "moderate",
  consoleTaming: "unsafe",
  domainTaming: "unsafe",
  errorTrapping: "none",       // 不让 SES 接管未捕获的异常: worker 里的失败照常成为 'error' 事件
  unhandledRejectionTrapping: "none",
});
