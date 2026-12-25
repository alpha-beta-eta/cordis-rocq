"use strict";
// 用法: node test/lint.js out/racket/examples.js out/racket/dsh.js
// 载荷 lint (lint.js, edsl/PROTOTYPE.md 10.15): test/lint/ 下每个反例文件头写明角色与期望报告的规则 (按出现次数),
// 逐个核对; 再确认生成的插件引用的载荷全部通过.

const fs = require("fs");
const path = require("path");
const assert = require("assert");
const { lint, entriesOf } = require("../lint.js");

const root = path.resolve(__dirname, "..");
const dir = path.join(__dirname, "lint");
let checks = 0;

for (const f of fs.readdirSync(dir).filter((x) => x.endsWith(".js")).sort()) {
  const text = fs.readFileSync(path.join(dir, f), "utf8");
  const role = /^\/\/ role: (\w+)/m.exec(text)[1];
  const expect = /^\/\/ expect:(.*)$/m.exec(text)[1].trim().split(/\s+/).filter(Boolean).sort();
  const rel = path.relative(root, path.join(dir, f));
  const { findings } = lint(new Map([[rel, role]]));
  const got = findings.map((x) => x.rule).sort();
  assert.deepStrictEqual(got, expect, `${f}: ${findings.map((x) => `${x.line}:${x.rule} ${x.msg}`).join("; ")}`);
  checks++;
  console.log(`ok - ${f} (${role}): ${expect.length ? expect.join(" ") : "没有问题"}`);
}

const gen = process.argv.slice(2);
const { findings, order } = lint(entriesOf(gen));
assert.deepStrictEqual(findings, [], findings.map((x) => `${x.file}:${x.line} ${x.rule} ${x.msg}`).join("\n"));
checks++;
console.log(`ok - 生成的插件引用的 ${order.length} 个载荷模块全部通过`);
console.log(`${checks} checks passed`);
