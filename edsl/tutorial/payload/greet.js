"use strict";
// 闭包载荷: 构造时拿到程序交来的参数 (这里是问候语), 返回宿主将来调用的函数.
module.exports = (word) => (who) => `${word}, ${who}!`;
