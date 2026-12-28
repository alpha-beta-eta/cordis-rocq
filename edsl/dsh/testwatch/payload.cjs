"use strict";
// 测试看守的闭包载荷: 工具, 状态页与文件改动的处理器. 状态在 state.cjs 的资源里.
function describe(s, paused) {
  const lines = [`command: ${JSON.stringify(s.command)}`, `dir: ${s.dir}`,
    `watching: ${paused ? "paused" : "yes"}`];
  if (s.running) lines.push("running now");
  else if (s.waiting) lines.push("a change was seen; a run is about to start");
  if (s.loop) lines.push("note: the tests seem to write into the watched directory; changes made during the last run did not start another");
  if (!s.last) return [...lines, "no result yet"].join("\n");
  const r = s.last;
  const exit = r.signal ? `signal ${r.signal}` : r.code === null ? null : `exit code ${r.code}`;
  lines.push(`last result: ${r.outcome}${exit ? ` (${exit})` : ""}, ${r.ms} ms, started ${r.at}`);
  if (r.files.length) lines.push(`changed files: ${r.files.slice(0, 20).join(", ")}${r.files.length > 20 ? `, and ${r.files.length - 20} more` : ""}`);
  if (r.tail) lines.push("output (end):", r.tail);
  return lines.join("\n");
}

const factories = Object.freeze({
  render: () => (_args, value) => [{ type: "text", text: String(value) }],
  status: (state, paused) => async () => describe(state.snapshot(), paused),
  run: (state, paused) => async () => { await state.run(); return describe(state.snapshot(), paused); },
  pause: (events) => async (args) => {
    if (typeof args?.paused !== "boolean") throw new Error("testwatch_pause: paused must be a boolean");
    events.emit("testwatch/pause", { paused: args.paused });
    return args.paused ? "automatic runs will pause" : "automatic runs will resume";
  },
  page: (state, paused) => (_req, res) => {
    res.statusCode = 200;
    res.setHeader("content-type", "text/plain; charset=utf-8");
    res.setHeader("cache-control", "no-store");
    res.end(`${describe(state.snapshot(), paused)}\n`);
  },
  changed: (state) => (_type, file) => state.changed(file),
});
module.exports = (kind, ...args) => factories[kind](...args);
