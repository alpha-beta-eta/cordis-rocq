// role: closure
// expect: opaque-module unresolved
// npm 包与找不到的相对模块: lint 看不到里面
const WebSocketLib = require("ws");
const helper = require("./no-such-helper");
module.exports = () => () => [WebSocketLib, helper];
