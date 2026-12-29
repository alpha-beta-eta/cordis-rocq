"use strict";
// 资源模块: 状态放在这里, 随插件卸载释放. release 要撤掉 acquire 做的事
module.exports = {
  acquire: (title) => ({ title, notes: [] }),
  release: (store) => { store.notes.length = 0; },
};
