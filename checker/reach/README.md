# reach：L4 的反例在真实 Cordis 上

`theories/ReachSpawn.v` 的两个反例照原样写成插件，在真实 Cordis 上运行，数 D 的组件体执行了几次（演算里的 `L-Begin`）。

| 脚本 | 对应 | 输入 | 结果 |
|---|---|---|---|
| `twice.mjs` | `twice`：A spawn G、P 后加载失败 | 一个：插入 A | D 开始两次 |
| `twice_rank.mjs` | `twice_rank`：没有失败 | 两个：重启 X、插入 D | D 开始两次 |

在 WSL 中运行（加载钩子见 [../README.md](../README.md)）：

```sh
node --import /mnt/d/cordis-rocq/checker/register.mjs twice.mjs        # dsh 自带的 Cordis
CORDIS_ENTRY=/mnt/d/cordis-latest/packages/core/src/index.ts \
  node --import /mnt/d/cordis-rocq/checker/register.mjs twice.mjs      # 上游 Cordis
```

2026-12-15 的结果：上游 cordiverse/cordis `2d9c081` 与 dsh 自带的那份（deepseek-harness `fcc0ad4`）上两个脚本都是"D began 2 time(s)"。

两处与演算不同，脚本按时机避开：

- Cordis 的 `provide` 在同名服务已注册时抛错，演算里是等待。所以 `twice.mjs` 里 Y 先等 100ms，等 A 的 P 撤走以后再 spawn 自己的 P。
- `twice_rank.mjs` 里"守卫拦住 X"由 R 的卸载要花 50ms 体现：X 重启后先等依赖者 R 卸载完，才处置自己的效应（包括子 fiber P），这段时间里 P 还可见，新插入的 D 就开始了。

结论见 [LOCALITY.md](../../docs/LOCALITY.md) 第 3.2 节末。
