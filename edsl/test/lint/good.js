// role: closure
// expect:
// 守纪律的载荷: 状态在资源里 (句柄 h), 调用期的工作经作用域 c
module.exports = (h, c) => async (args) => {
  const r = await c.within((k) => k.run(process.execPath, ["-e", "1"]));
  h.count += 1;
  return { code: r.code, args };
};
