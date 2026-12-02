# 启动前的预测 (checker/predict.mjs)

宿主服务: 真实宿主的服务图 (90 个)。依赖取插件对象声明的 inject, 提供取声明的 provide 与源码里的 provide/set/super。预测不含插件自己的失败。

| 插件 | 预测 | 实际 (Cordis, 宿主桩) | 对照 |
|---|---|---|---|
| cc-safety-net | 加载不了 | not installed | — |
| deep-view | 运行 | ACTIVE | agrees |
| ds-harness-remote | 运行 | ACTIVE | agrees |
| dsh-agent-compare | 运行 | ACTIVE | agrees |
| dsh-connect-workbuddy | 运行 | ACTIVE | agrees |
| dsh-context | 运行 | ACTIVE | agrees |
| dsh-cost-meter | 运行 | ACTIVE | agrees |
| dsh-free-search | 运行 | ACTIVE | agrees |
| dsh-genui | 运行 | ACTIVE | agrees |
| dsh-image-gen | 运行 | ACTIVE | agrees |
| dsh-mnemon | 运行 | FAILED | failed (outside the prediction) |
| dsh-mobile-plugin | 运行 | ACTIVE | agrees |
| dsh-onebot-qq | 运行 | ACTIVE | agrees |
| dsh-ops | 运行 | ACTIVE | agrees |
| dsh-pet | 运行 | ACTIVE | agrees |
| dsh-plugin-wallpaper-engine | 运行 | ACTIVE | agrees |
| dsh-prime-memory | 运行 | ACTIVE | agrees |
| dsh-remote | 运行 | ACTIVE | agrees |
| dsh-session-superagent | 运行 | ACTIVE | agrees |
| dsh-token-diet | 运行 | ACTIVE | agrees |
| dsh-whale-widget | 运行 | ACTIVE | agrees |
| dsh-windows-mcp | 运行 | ACTIVE | agrees |
| dshmarket | 运行 | ACTIVE | agrees |
| michengai__dsh-archive-manager | 加载不了 | not installed | — |
| michengai__dsh-codex-ui | 停下 | PENDING | agrees |
| michengai__dsh-skills-manager | 运行 | ACTIVE | agrees |
| tencent-connect__dsh-qqbot | 运行 | ACTIVE | agrees |
| xmanrui__dsh-im | 运行 | ACTIVE | agrees |

## 停下的原因

```
cc-safety-net cannot be loaded (not a Cordis plugin (no apply method))
```

```
michengai__dsh-archive-manager cannot be loaded (domain 'workspace' global schema must not accept null: null is the medium's "never written" sentinel, so a stored null could not round-trip)
```

```
michengai__dsh-codex-ui will not run
  needs profileContext: neither the host nor any listed plugin provides it
```


对照: 25 个可比的插件中 25 个与预测一致; 1 个在宿主桩上失败、装不上或预测未定, 不在比较之内:

- dsh-mnemon: FAILED: invalid config:
  - dsh-mnemon: Runtime MEMORY.md limit must be an integer within 1..[stub dsh-mnemon-source-runtime/con
