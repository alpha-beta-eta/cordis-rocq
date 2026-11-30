"use strict";
// 测试用的最小 WebSocket 服务器(RFC 6455 的握手与不分片的帧,不引外部库):文本消息回 "echo:" + 原文,
// 对端的关闭帧回一个关闭帧。conns 是开着的连接,每项记下路径与是不是由客户端发起关闭。
const http = require("http");
const crypto = require("crypto");

function frame(op, data) {
  const n = data.length;
  const head = n < 126 ? Buffer.from([0x80 | op, n]) : Buffer.from([0x80 | op, 126, n >> 8, n & 255]);
  return Buffer.concat([head, data]);
}
function parse(buf) {
  if (buf.length < 2) return null;
  const op = buf[0] & 15, masked = buf[1] & 128;
  let len = buf[1] & 127, off = 2;
  if (len === 126) { if (buf.length < 4) return null; len = buf.readUInt16BE(2); off = 4; }
  else if (len === 127) { if (buf.length < 10) return null; len = Number(buf.readBigUInt64BE(2)); off = 10; }
  const mask = masked ? buf.subarray(off, off + 4) : null;
  if (masked) off += 4;
  if (buf.length < off + len) return null;
  const data = Buffer.from(buf.subarray(off, off + len));
  if (mask) for (let i = 0; i < data.length; i++) data[i] ^= mask[i & 3];
  return { op, data, size: off + len };
}

function wsServer(port, host = "127.0.0.1") {
  const conns = new Set();
  const server = http.createServer((_, res) => res.end());
  server.on("upgrade", (req, sock) => {
    const accept = crypto.createHash("sha1")
      .update(req.headers["sec-websocket-key"] + "258EAFA5-E914-47DA-95CA-C5AB0DC85B11").digest("base64");
    sock.write(`HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: ${accept}\r\n\r\n`);
    const c = { sock, path: req.url, closedByClient: false };
    conns.add(c);
    let buf = Buffer.alloc(0);
    sock.on("data", (d) => {
      buf = Buffer.concat([buf, d]);
      for (let f; (f = parse(buf));) {
        buf = buf.subarray(f.size);
        if (f.op === 1) sock.write(frame(1, Buffer.from("echo:" + f.data.toString())));
        else if (f.op === 8) { c.closedByClient = true; sock.end(frame(8, f.data.subarray(0, 2))); }
        else if (f.op === 9) sock.write(frame(10, f.data));
      }
    });
    sock.on("close", () => conns.delete(c));
    sock.on("error", () => {});
  });
  const ready = new Promise((r) => server.listen(port, host, r));
  return {
    conns, ready,
    dropAll() { for (const c of conns) c.sock.destroy(); },
    close() { for (const c of conns) c.sock.destroy(); return new Promise((r) => server.close(r)); },
  };
}

module.exports = { wsServer };
