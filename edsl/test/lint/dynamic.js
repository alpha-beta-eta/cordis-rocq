// role: closure
// expect: dynamic dynamic dynamic dynamic
// lint 追不到的写法: 报出来, 而不是放过
module.exports = (name, src) => async () => {
  require(name);
  eval(src);
  new Function(src);
  return import("./x.js");
};
