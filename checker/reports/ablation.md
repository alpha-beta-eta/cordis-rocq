# 基线与消融 (checker/ablation.sh)

> 这是检查器改进之前的一遍 (落定上限 2 秒，故障按调用序号定位)，存档备查。论文的表用改进后的检查器：完整配置 50 个见证、22 个缺陷、3,251 条序列、累计 52.0 分钟、实际 3.4 分钟，没有不稳定的见证，也不必单独重跑。六种配置各自找到的缺陷数，两遍相同。复现见 [REPRODUCE.md](../REPRODUCE.md) 第 3 步。

输出目录: `/root/cordis-ablation/out`。同一批插件 (基准时的版本), 同一份 dsh 源码 (fcc0ad46), 同样的快照与判据, 只改用哪些模板。
"已确认缺陷": 按根因去重, 且真实宿主上复现 (R 或 D, 见 ablation-defects.json)。"新增": 相对只装上卸载再装的基线。

| 配置 | 见证 | 不稳定 | 桩伪象 | 未归类 | 已确认缺陷 | 相对基线新增 | 相对完整配置缺少 | 运行次数 | 子进程分钟 | 墙钟分钟 |
|---|---|---|---|---|---|---|---|---|---|---|
| plain: install/dispose/reinstall only | 9 | 0 | 1 | 0 | 9 | 0 | 13 | 47 | 3.0 | 0.9 |
| no-fault-restart: full − fault injection − provider restart | 13 | 0 | 1 | 0 | 13 | 4 | 9 | 1618 | 85.0 | 6.0 |
| no-fault: full − fault injection | 30 | 2 | 1 | 0 | 15 | 6 | 7 | 3244 | 171.2 | 11.5 |
| no-restart: full − provider restart | 31 | 0 | 1 | 0 | 20 | 11 | 2 | 2272 | 125.0 | 8.9 |
| no-late: full − late service | 45 | 2 | 1 | 0 | 21 | 12 | 1 | 2364 | 131.8 | 9.2 |
| full: full (all templates + pair) | 48 | 2 | 1 | 0 | 22 | 13 | 0 | 3869 | 202.1 | 13.6 |

## plain

模板: plain; 并行 16

- 相对完整配置缺少: A-dsh-ops, A-dsh-remote, A-dshmarket, A-free-search, A-qqbot, A-whale-widget, A-workbuddy, C-ds-harness-remote, C-dsh-remote, C-dshRemote-pair, C-dshmarket, C-free-search, C-token-diet
- 单独重跑: dsh-mobile-plugin
- 无结论 (装不上): michengai__dsh-archive-manager

## no-fault-restart

模板: plain, late, pair; 并行 16

- 相对完整配置缺少: A-dsh-ops, A-dsh-remote, A-dshmarket, A-free-search, A-qqbot, A-whale-widget, A-workbuddy, C-dshmarket, C-free-search
- 相对基线新增: C-ds-harness-remote, C-dsh-remote, C-dshRemote-pair, C-token-diet
- 单独重跑: dsh-mobile-plugin, dsh-prime-memory
- 无结论 (装不上): michengai__dsh-archive-manager

## no-fault

模板: plain, late, restart, pair; 并行 16

- 相对完整配置缺少: A-dsh-ops, A-dsh-remote, A-dshmarket, A-free-search, A-qqbot, A-whale-widget, A-workbuddy
- 相对基线新增: C-ds-harness-remote, C-dsh-remote, C-dshRemote-pair, C-dshmarket, C-free-search, C-token-diet
- 单独重跑: dsh-mobile-plugin, dsh-prime-memory
- 不稳定: dsh-mobile-plugin-restart-webServer, dsh-mobile-plugin-restart-webStartup
- 无结论 (装不上): michengai__dsh-archive-manager

## no-restart

模板: plain, fault, late, pair; 并行 16

- 相对完整配置缺少: C-dshmarket, C-free-search
- 相对基线新增: A-dsh-ops, A-dsh-remote, A-dshmarket, A-free-search, A-qqbot, A-whale-widget, A-workbuddy, C-ds-harness-remote, C-dsh-remote, C-dshRemote-pair, C-token-diet
- 单独重跑: dsh-mobile-plugin, dsh-prime-memory
- 最短故障点不同, 按 samePrefix 归入基准的根因: dsh-ops-fault-systemPrompt.section-3
- 无结论 (装不上): michengai__dsh-archive-manager

## no-late

模板: plain, fault, restart, pair; 并行 16

- 相对完整配置缺少: C-dsh-remote
- 相对基线新增: A-dsh-ops, A-dsh-remote, A-dshmarket, A-free-search, A-qqbot, A-whale-widget, A-workbuddy, C-ds-harness-remote, C-dshRemote-pair, C-dshmarket, C-free-search, C-token-diet
- 单独重跑: dsh-mobile-plugin, dsh-prime-memory
- 最短故障点不同, 按 samePrefix 归入基准的根因: dsh-ops-fault-systemPrompt.section-4
- 不稳定: dsh-mobile-plugin-restart-webServer, dsh-mobile-plugin-restart-webStartup
- 无结论 (装不上): michengai__dsh-archive-manager

## full

模板: plain, fault, late, restart, pair; 并行 16

- 相对基线新增: A-dsh-ops, A-dsh-remote, A-dshmarket, A-free-search, A-qqbot, A-whale-widget, A-workbuddy, C-ds-harness-remote, C-dsh-remote, C-dshRemote-pair, C-dshmarket, C-free-search, C-token-diet
- 单独重跑: dsh-mobile-plugin, dsh-prime-memory
- 最短故障点不同, 按 samePrefix 归入基准的根因: dsh-ops-fault-systemPrompt.section-4
- 不稳定: dsh-mobile-plugin-restart-webServer, dsh-mobile-plugin-restart-webStartup
- 无结论 (装不上): michengai__dsh-archive-manager

## 完整配置与基准的 50 个见证

- 基准有, 这次没有: dsh-ops-fault-systemPrompt.section-2, dsh-mobile-plugin-restart-webServer, dsh-mobile-plugin-restart-webStartup
- 这次有, 基准没有: dsh-ops-fault-systemPrompt.section-4

