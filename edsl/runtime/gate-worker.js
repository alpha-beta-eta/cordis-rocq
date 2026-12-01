"use strict";
// gate-worker.js — Worker 线程里的模块闸门(gate.js)。同步的解析钩子不被线程继承,所以闸门开着时 worker 原语
// 开线程以 --require 预加载这个文件:在线程里装上钩子,线程的入口脚本按 Worker 脚本的角色查。
require("./gate.js").useGate({ worker: true });
