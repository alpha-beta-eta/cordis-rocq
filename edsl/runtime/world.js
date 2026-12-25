"use strict";
// world.js — 外部世界里几种常用读取的作答(edsl/PROTOTYPE.md 10.57)。外部读取(errors/Async.v 的 EExt,10.20)的回答由宿主给,
// 这里给出两种宿主都用得上的:读文件、读设置。dsh 的世界(dsh.js 的 dshWorld)用它们;测试与别的宿主也可以拿来拼自己的世界。
// 回答是数据(运行时再结构化克隆、深冻结),之后只能交给对象语言的组合子;同一次运行里同一个请求同一个回答(运行时记住),
// 要重新读是 reconfigure 的事。
//
//   { kind: "file", path, as? }
//     path 是绝对路径,或以 "~/" 开头(相对用户主目录);别的写法拒绝:没有隐含的基准目录,回答才只由请求决定。
//     as 是 "text"(默认,UTF-8 字符串)或 "json"(解析后的数据)。文件不存在答 null(确定的回答,程序可以按它分支);
//     超过 1 MiB、不是普通文件、读不了、JSON 解析失败都拒绝(加载失败,种类 external)。
//   { kind: "setting", ns, field? }
//     宿主设置里条目 ns(配置条目的 id)当前的值,经 settings.describe({ redactSecrets: true }):密钥已脱敏,进不了控制流。
//     field 是点分的路径,取值里的一项;条目不在(没装、没在运行、没有表单)或路径上没有这一项都答 null。
//     要宿主给出 settings 服务(dshWorld 从提问的 fiber 的 ctx 取)。
const fs = require("fs");
const os = require("os");
const path = require("path");

const FILE_MAX = 1 << 20;

function readFileAnswer(req) {
  const { path: p, as = "text" } = req;
  if (typeof p !== "string" || p === "") throw new Error("file: path must be a non-empty string");
  if (as !== "text" && as !== "json") throw new Error(`file: as must be "text" or "json", got ${JSON.stringify(as)}`);
  for (const k of Object.keys(req)) if (!["kind", "path", "as"].includes(k)) throw new Error(`file: unknown field ${k}`);
  let file;
  if (p.startsWith("~/")) file = path.join(os.homedir(), p.slice(2));
  else if (path.isAbsolute(p)) file = p;
  else throw new Error(`file: path must be absolute or start with ~/, got ${p}`);
  let st;
  try { st = fs.statSync(file); } catch (e) { if (e.code === "ENOENT" || e.code === "ENOTDIR") return null; throw e; }
  if (!st.isFile()) throw new Error(`file: ${p} is not a regular file`);
  if (st.size > FILE_MAX) throw new Error(`file: ${p} is larger than ${FILE_MAX} bytes`);
  const text = fs.readFileSync(file, "utf8");
  if (as === "text") return text;
  try { return JSON.parse(text); } catch (e) { throw new Error(`file: ${p} is not JSON (${e.message})`); }
}

function readSettingAnswer(req, settings) {
  const { ns, field } = req;
  if (typeof ns !== "string" || ns === "") throw new Error("setting: ns must be a non-empty string");
  if (field !== undefined && (typeof field !== "string" || field === "")) throw new Error("setting: field must be a non-empty string");
  for (const k of Object.keys(req)) if (!["kind", "ns", "field"].includes(k)) throw new Error(`setting: unknown field ${k}`);
  if (!settings || typeof settings.describe !== "function") throw new Error("setting: the host has no settings service");
  const row = settings.describe({ redactSecrets: true }).find((d) => d.ns === ns);
  if (!row) return null;
  let v = row.value;
  if (field !== undefined)
    for (const seg of field.split(".")) {
      if (v === null || typeof v !== "object" || !Object.hasOwn(v, seg)) return null;
      v = v[seg];
    }
  return v === undefined ? null : v;
}

// 按 kind 分派;不认识的 kind 交回 undefined(拒绝)。host 给出宿主的服务:{ settings }
function answer(req, host = {}) {
  if (req === null || typeof req !== "object") return undefined;
  if (req.kind === "file") return readFileAnswer(req);
  if (req.kind === "setting") return readSettingAnswer(req, host.settings);
  return undefined;
}

module.exports = { answer, readFileAnswer, readSettingAnswer, FILE_MAX };
