// role: closure
// expect: effect-api effect-api effect-api effect-api effect-api
// 直接起计时器、WebSocket、文件监视器: 都不归任何人; 给计时器起别名也逃不过
const fs = require("fs");
const { watchFile } = require("node:fs");
module.exports = (url, p) => () => {
  setInterval(() => {}, 1000);
  const later = setTimeout;
  later(() => {}, 5);
  new WebSocket(url);
  fs.watch(p, () => {});
  return watchFile;
};
