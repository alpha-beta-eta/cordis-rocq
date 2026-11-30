"use strict";
// 测试用的 Worker 脚本: 顶层抛错, 线程起来之后才知道.
throw new Error("boom in worker");
