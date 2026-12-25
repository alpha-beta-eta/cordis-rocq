"use strict";
// 闭包载荷在 SES Compartment 里加载的反例 (edsl/PROTOTYPE.md 10.24; docs/research/isolation.md 课题 2 第 4 步).
// 运行: EDSL_SES=1 SES_DIR=<ses 所在目录> node -r ./test/ses/lockdown.cjs test/ses/compartment.js
const assert = require("assert");
const path = require("path");
if (process.env.EDSL_SES !== "1" || typeof Compartment !== "function") {
  console.error("needs EDSL_SES=1 and node -r ./test/ses/lockdown.cjs"); process.exit(2);
}
const { I } = require("../../runtime/rt.js");
const P = (f) => "test/ses/payload/" + f;
const call = (f, ...args) => I.lazy(P(f), args)();
const fails = (f, re) => assert.throws(() => call(f), re, f);

// 正例: 原有的闭包载荷照常工作
assert.strictEqual(I.lazy("payload/echo.js", ["ls"])("-l"), "ls -l");
// 帮手模块与 path 可用; path 是包装, 赋值抛错, 宿主的 path.join 不变
assert.strictEqual(call("helper.js", "ab"), "abab,b.txt,no");
assert.strictEqual(typeof path.join, "function");
// 写 globalThis 只写到自己的全局; 没有 process
assert.strictEqual(call("global.js"), "undefined,number");
assert.strictEqual(globalThis.leak, undefined);
// 间接 eval 与 Function 也在 Compartment 里
assert.strictEqual(call("evalfn.js"), "undefined,undefined");
// 被拒绝或拿不到的
fails("proto.js", TypeError);
assert.strictEqual(Object.prototype.polluted, undefined);
fails("child.js", /may not require "child_process"/);
fails("builtin.js", /getBuiltinModule/); // process 读到 undefined
fails("timer.js", /setTimeout/); // setTimeout 读到 undefined
// 交给载荷构造的参数已 harden (第 3 步): 运行时自己的对象图传递地冻结; 原型没冻结的 (这里是一个流) 不碰
{
  const { PassThrough } = require("stream");
  const cfg = { nested: { y: 0 }, list: [1] };
  const fn = () => 1;
  const proc = Object.freeze({ stream: new PassThrough() });
  assert.strictEqual(call("mutate.js", cfg, fn, proc), "threw,threw,threw,threw,threw,writable");
  assert.ok(Object.isFrozen(cfg.nested) && Object.isFrozen(fn) && !Object.isFrozen(proc.stream));
  assert.ok(!Object.isFrozen(Object.getPrototypeOf(proc.stream)), "Node 的流原型没有被连带冻结");
}
console.log("compartment: 9 checks passed");
