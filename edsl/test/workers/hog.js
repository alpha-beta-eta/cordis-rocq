"use strict";
// 测试用的 Worker 脚本: 一直分配内存, 直到撞上 resourceLimits (看 limits 选项)
const keep = [];
for (;;) keep.push(new Array(1e6).fill(keep.length));
