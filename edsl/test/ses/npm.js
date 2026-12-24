"use strict";
// 闭包载荷经策略用 npm 包 (docs/research/isolation.md 课题 2 第 5 步). 包来自 dsh-remote 的 node_modules, 不在就跳过.
// 运行: EDSL_SES=1 EDSL_SES_POLICY=test/ses/npm/policy.json SES_DIR=... node -r ./test/ses/lockdown.cjs test/ses/npm.js
const assert = require("assert");
const fs = require("fs");
const pol = JSON.parse(fs.readFileSync(process.env.EDSL_SES_POLICY, "utf8"));
if (!fs.existsSync(pol.paths[0])) { console.log("npm: dsh-remote 的 node_modules 不在, 跳过"); process.exit(0); }
const { I } = require("../../runtime/rt.js");
const call = (w) => I.lazy("test/ses/payload/npm.js", [w])();
assert.strictEqual(call("nacl"), "64,4");
assert.strictEqual(call("asn1"), "cordis");
assert.match(call("ssh2"), /^function,ssh-ed25519$/);
assert.throws(() => call("absent"), /may not require package "cpu-features"/);
assert.throws(() => call("reach"), /outside node_modules|may not reach outside/);
console.log("npm: 5 checks passed");
