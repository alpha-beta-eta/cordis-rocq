"use strict";
// racket/parts/late.rkt 的工具闭包:调用时经引用取服务
module.exports = (ref) => () => ref.get();
