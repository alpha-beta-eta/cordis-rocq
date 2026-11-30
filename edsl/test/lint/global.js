// role: closure
// expect: global global global
// 进程全局: 跨实例共享, 卸载不撤销. process.execPath 是只读常量, 不报
module.exports = () => () => {
  globalThis.__edslCache = new Map();
  process.env.EDSL_MODE = "on";
  process.on("exit", () => {});
  return process.execPath;
};
