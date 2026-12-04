"use strict";
// npm 包 (dsh-remote 的依赖) 在各自的 Compartment 里求值, 权限照 test/ses/npm/policy.json
module.exports = (which) => () => {
  if (which === "nacl") {
    const nacl = require("tweetnacl");
    const h = nacl.hash(new Uint8Array([1, 2, 3]));
    return h.length + "," + nacl.randomBytes(4).length;
  }
  if (which === "asn1") {
    const { BerWriter, BerReader } = require("asn1");
    const w = new BerWriter(); w.writeString("cordis");
    return new BerReader(w.buffer).readString();
  }
  if (which === "ssh2") {
    const { Client, utils } = require("ssh2");
    const k = utils.generateKeyPairSync("ed25519");
    return typeof Client + "," + k.public.split(" ")[0];
  }
  if (which === "absent") return require("cpu-features");
  if (which === "reach") return require("tweetnacl/../../package.json");
};
