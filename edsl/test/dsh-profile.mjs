// dsh 宿主测试的第一个 import (只有副作用): fork 线上打开 dsh 宿主剖面 (runtime/dsh-fork.js, edsl/FREER.md 33.8)。
// 要在改写的插件 import 之前生效: 包装模块一 import 就调 toCordis, 调度方式 (patient) 那时就定了。dsh 一代上什么也不做
import { createRequire } from 'node:module'
const require = createRequire(import.meta.url)
const { cordisProfile } = require('../runtime/cordis.js')
if (cordisProfile().generation === 'fork-rc16') require('../runtime/dsh-fork.js').useDshProfile()
