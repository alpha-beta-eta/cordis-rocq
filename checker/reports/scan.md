# 静态扫描 (checker/scan.mjs)

由 `node scan.mjs` 生成。只认字面的键与名字, 是 lint, 不是证明。

## 未注入读取 (S1)

| 插件 | 审计 S1 | 扫描 | 未注入读取的服务 (首处) |
|---|---|---|---|
| cc-safety-net | — | — | — |
| deep-view | ✗ | agree | `agents` (src/host/install.js:36), `locale` (client.js:2754), `slots` (client.js:2767), `uiConversation` (client.js:2766) |
| ds-harness-remote | ✗ | agree | `attachments` (dist/index.js:112976), `hmr` (dist/index.js:113164), `loader` (dist/index.js:113152), `locale` (dist/client.github.js:7803), `pluginManager` (dist/index.js:113147), `schedule` (dist/index.js:112938), `sessionPersistence` (dist/index.js:112960), `sessionQuery` (dist/index.js:112958), `sessionTitle` (dist/codex/virtual-live.js:76), `sessions` (dist/index.js:112959), `slots` (dist/client.github.js:7963), `subprocess` (dist/index.js:112937), `uiWorkspace` (dist/client.github.js:7859), `webApp` (dist/index.js:112964), `webServer` (dist/index.js:112769), `workspaceRegistry` (dist/index.js:112961), `workspaces` (dist/client.github.js:7854) |
| dsh-agent-compare | △ | agree | `agentDefaultModel` (lib/host/routes.js:17), `agentPresets` (lib/host/index.js:201), `approval` (lib/host/index.js:218), `llm` (lib/host/index.js:673), `profileContext` (lib/host/index.js:397), `sandbox` (lib/host/index.js:369), `sessionController` (lib/host/index.js:371), `sessionProjections` (lib/host/routes.js:6), `sessions` (lib/client.js:994), `subagents` (lib/host/index.js:352), `workingDirectory` (lib/host/index.js:438) |
| dsh-connect-workbuddy | △ | agree | `agents` (lib/index.js:14798), `attachments` (lib/index.js:16829), `locale` (lib/client.js:16959), `slots` (lib/client.js:17020), `systemPrompt` (lib/index.js:2088) |
| dsh-context | ✗ | agree | `agentPresets` (lib/index.js:32), `agents` (lib/index.js:32), `attachments` (lib/index.js:25), `connection` (lib/client.js:60), `credentials` (lib/index.js:26), `deepseekAccount` (lib/index.js:26), `inputTriggers` (lib/client.js:60), `llm` (lib/index.js:26), `pluginNavigation` (lib/client.js:60), `sessionPersistence` (lib/index.js:32), `sessionProjectionCache` (lib/index.js:32), `sessionProjections` (lib/index.js:32), `sessionQuery` (lib/index.js:25), `sessions` (lib/client.js:60), `settings` (lib/index.js:26), `sidebarRight` (lib/client.js:60), `skills` (lib/index.js:32), `storageDomain` (lib/index.js:32), `tools` (lib/index.js:26), `uiConversation` (lib/client.js:60), `uiWorkspace` (lib/client.js:60), `workspaceRegistry` (lib/index.js:32) |
| dsh-cost-meter | ✗ | agree | `agentDefaultModel` (lib/index.js:1387), `agents` (lib/native-search-billing.js:393), `connection` (lib/client.js:11), `credentials` (lib/aliyun-balance.js:270), `deepseekAccount` (lib/index.js:1293), `llm` (lib/index.js:1166), `loader` (lib/billion-context-peer.js:42), `locale` (lib/client.js:11), `pluginManager` (lib/billion-context-peer.js:44), `profileContext` (lib/billion-context-peer.js:44), `remote` (lib/client.openrouter.js:2), `sessionPersistence` (lib/repair-sessions-cli.js:75), `sessionQuery` (lib/trajectory.js:233), `sessions` (lib/billion-context-billing.js:20), `settings` (lib/index.js:895), `slots` (lib/client.js:11), `tokenMeter` (lib/context-costs.js:99), `webServer` (lib/custom-balance.js:29) |
| dsh-free-search | △ | agree | `connection` (lib/index.js:2471), `credentials` (lib/index.js:1638), `layout` (lib/client.js:4198), `slots` (lib/client.js:4026) |
| dsh-genui | ✓ | scan only | `layout` (lib/genui-runtime.js:99), `locale` (lib/client.js:1424), `slots` (lib/client.js:1496) |
| dsh-image-gen | ✓ | scan only | `approval` (lib/index.js:4662), `configForms` (lib/client.js:132092), `fs` (lib/index.js:1767), `locale` (lib/client.js:132095), `ptcRuntime` (lib/index.js:4668), `remote` (lib/client.js:132141), `sandboxPolicy` (lib/index.js:4664), `settingsScope` (lib/client.js:132093), `slots` (lib/client.js:132123) |
| dsh-mnemon | ✗ | agree | `agentDefaultModel` (lib/index.js:14202), `agentPresets` (lib/index.js:14491), `agentTeams` (lib/index.js:9247), `approval` (lib/index.js:14770), `betterSidebar` (lib/client.js:30193), `configEditor` (lib/index.js:422), `credentials` (lib/index.js:20094), `directoryPicker` (lib/index.js:17752), `layout` (lib/client.js:29186), `llm` (lib/index.js:14232), `locale` (lib/client.js:12504), `permissionPresets` (lib/index.js:14768), `profileContext` (lib/bundle.js:9), `sandboxPolicy` (lib/index.js:14769), `sessionTitle` (lib/index.js:9186), `sessions` (lib/client.js:30439), `slots` (lib/client.js:357), `uiWorkspace` (lib/client.js:25222), `workingDirectory` (lib/index.js:14493), `workspaces` (lib/client.js:30440) |
| dsh-mobile-plugin | △ | agree | `agentTeams` (lib/mobile/session-team.js:41), `connection` (lib/mobile/host-bridge/transport.js:162), `credentials` (lib/remote/runtime.cjs:14), `directoryPicker` (lib/mobile/directory-browse.js:268), `jobController` (lib/mobile/jobs-control.js:59), `llm` (lib/mobile/git.js:452), `pluginNavigation` (lib/client.js:2740), `profileContext` (lib/mobile/plugin-update.js:127), `schedule` (lib/mobile/schedule-edit.js:214), `sessionController` (lib/mobile/host-bridge/session-model.js:7), `sessionPersistence` (lib/shared/session-storage.cjs:13), `shell` (lib/remote/local.cjs:81), `tools` (lib/mobile/extensions.js:174), `typert` (lib/mobile/host-bridge/endpoints.js:188), `typertGateway` (lib/mobile/host-bridge/transport.js:78), `web` (lib/mobile/host-settings.js:283), `workspaceRegistry` (lib/mobile/host-bridge/shims.js:129) |
| dsh-onebot-qq | △ | agree | `configEditor` (lib/settings-remote.js:289), `connection` (lib/commands.js:642), `loader` (lib/index.js:474), `locale` (lib/client.js:2334), `remote` (lib/client.js:2338), `sessionTitle` (lib/index.js:64), `slots` (lib/client.js:2342), `userQuestions` (lib/ask-tool.js:21) |
| dsh-ops | ✗ | agree | `agents` (lib/discovery/controller.js:270), `approval` (lib/shells/approval.js:26), `configEditor` (lib/config-updates.js:112), `fs` (lib/execution/files.js:34), `ptcRuntime` (lib/integration/diagnostics.js:67), `shellEnv` (lib/shells/host-tool.js:72), `workingDirectory` (lib/adapter/dsh/working-directory.js:4) |
| dsh-pet | ✗ | agree | `authorization` (lib/app.js:36573), `commandUi` (lib/client.js:18627), `deepseekAccount` (lib/app.js:7711), `locale` (lib/client.js:18596), `remote` (lib/client.js:18643), `sessions` (lib/client.js:18621), `sidebarRight` (lib/client.js:18048), `sidebarRightTabs` (lib/client.js:18052), `slots` (lib/client.js:18081), `uiWorkspace` (lib/client.js:18619) |
| dsh-plugin-wallpaper-engine | △ | agree | `loader` (lib/shim-seed.js:130), `locale` (lib/client.js:1657), `sidebarRight` (lib/client.js:4923), `sidebarRightTabs` (lib/client.js:4922), `slots` (lib/client.js:4903) |
| dsh-prime-memory | ✗ | agree | `agentDefaultModel` (dist/llm.js:72), `agents` (dist/hooks/recall.js:304), `locale` (dist/client.js:40220), `sessionPersistence` (dist/hooks/recall.js:661), `sessions` (dist/hooks/recall.js:627), `slots` (dist/client.js:52312) |
| dsh-remote | ✗ | agree | `agents` (lib/main.js:3367), `commands` (lib/main.js:3494), `directoryPicker` (lib/main.js:3678), `jobs` (lib/main.js:1187), `llm` (lib/main.js:1409), `loader` (lib/main.js:4560), `sandboxPolicy` (lib/main.js:1957), `skills` (lib/remote-skills.js:300), `workspaceRegistry` (lib/main.js:3726) |
| dsh-session-superagent | △ | agree | `goals` (lib/index.js:544) |
| dsh-token-diet | △ | agree | `agents` (lib/index.js:108), `sessionPersistence` (lib/index.js:107) |
| dsh-whale-widget | △ | agree | `deepseekAccount` (lib/index.js:1189), `sessionTitle` (lib/index.js:1007) |
| dsh-windows-mcp | ✗ | agree | `agents` (lib/index.js:546), `connection` (lib/index.js:1013), `locale` (lib/client.js:705), `sessions` (lib/index.js:322), `slots` (lib/client.js:1827) |
| dshmarket | ✗ | agree | `agentDefaultModel` (lib/index.js:445), `agents` (lib/index.js:135), `connection` (lib/index.js:168), `hmr` (lib/routes.js:3267), `llm` (lib/index.js:443), `locale` (client/client.js:25235), `pluginManager` (lib/index.js:293), `profileContext` (lib/index.js:236), `slots` (client/client.js:25245) |
| michengai__dsh-archive-manager | ✗ | agree | `agents` (lib/workspace.js:1193), `locale` (lib/sidebar-entry.js:180), `remote` (lib/client.js:27), `sessionProjectionCache` (lib/workspace.js:606), `sessions` (lib/workspace.js:454), `slots` (lib/sidebar-entry.js:219), `spillStore` (lib/workspace.js:1073), `storageDomain` (lib/workspace.js:499), `uiWorkspace` (lib/client.js:27) |
| michengai__dsh-codex-ui | — | — | `agentDefaultModel` (lib/composer-plugin.mjs:498), `connection` (lib/index.mjs:739), `inputTriggers` (lib/client.js:10155), `layout` (lib/client.js:12290), `locale` (lib/session-title-plugin.mjs:2196), `pluginNavigation` (lib/client.js:12334), `remote` (lib/client.js:5362), `sessions` (lib/client.js:15912), `settings` (lib/session-title-plugin.mjs:2195), `slots` (lib/client.js:10236), `uiWorkspace` (lib/client.js:12313), `workspaces` (lib/client.js:14300) |
| michengai__dsh-skills-manager | △ | agree | `agentPresets` (lib/preset-skills.js:158), `agents` (lib/index.js:255), `workspaceRegistry` (lib/index.js:161) |
| tencent-connect__dsh-qqbot | ✗ | agree | `agentPresets` (lib/session/session-manager.js:125), `attachments` (lib/media/vision-tool.js:230), `llm` (lib/media/vision-tool.js:229), `sidebarRight` (lib/client.js:1003), `sidebarRightTabs` (lib/client.js:1002), `slots` (lib/client.js:1004), `tools` (lib/gateway/bootstrap.js:65), `userQuestions` (lib/features/question-channel.js:34) |
| xmanrui__dsh-im | △ | agree | `agentPresets` (lib/index.js:297), `agents` (lib/index.js:322), `pluginManager` (lib/index.js:322), `uiWorkspace` (lib/client.js:25726) |

与审计一致 24/26; 只有扫描报的 2, 只有审计报的 0。

## 跨插件撞名 (R3)

| 服务 | 方法 | 名字 | 插件 |
|---|---|---|---|
| — | — | — | — |

## 多个插件登记到同一个扩展点 (slots: 预期如此, 不算撞名)

| 名字 | 插件 |
|---|---|
| `conversation.chat.turnTail` | deep-view, dsh-mnemon |
| `plugins.row.config` | ds-harness-remote, dsh-free-search, dsh-mnemon, dsh-ops |
| `plugins.bundle.config` | ds-harness-remote, dsh-free-search, dsh-mnemon, dsh-onebot-qq, michengai__dsh-archive-manager |
| `plugins.detail.actions` | ds-harness-remote, dsh-mnemon |
| `settings.section` | dsh-connect-workbuddy, dsh-mobile-plugin, dsh-pet, dsh-plugin-wallpaper-engine, dshmarket, michengai__dsh-codex-ui, xmanrui__dsh-im |
| `settings.section.icon` | dsh-connect-workbuddy, dshmarket, michengai__dsh-codex-ui |
| `conversation.input.right` | dsh-connect-workbuddy, dsh-token-diet |
| `main` | dsh-connect-workbuddy, dsh-free-search, dsh-mnemon, dsh-onebot-qq, dsh-token-diet, dshmarket, michengai__dsh-archive-manager |
| `sidebar.panellist` | dsh-connect-workbuddy, dsh-free-search, dsh-mnemon, dsh-onebot-qq, dsh-token-diet, dshmarket, michengai__dsh-archive-manager |
| `conversation.composer.dock` | dsh-connect-workbuddy, dsh-session-superagent, dsh-token-diet |
| `conversation.view` | dsh-mnemon, dsh-session-superagent |
| `sidebar.right.pane.tab` | dsh-pet, dsh-plugin-wallpaper-engine |
| `shell.overlay` | dsh-pet, dshmarket |
| `conversation.input.overlay` | dsh-token-diet, michengai__dsh-codex-ui |

## 每个插件扫到的字面登记名个数

| 插件 | 个数 |
|---|---|
| cc-safety-net | 0 |
| deep-view | 2 |
| ds-harness-remote | 10 |
| dsh-agent-compare | 0 |
| dsh-connect-workbuddy | 8 |
| dsh-context | 0 |
| dsh-cost-meter | 0 |
| dsh-free-search | 4 |
| dsh-genui | 0 |
| dsh-image-gen | 0 |
| dsh-mnemon | 13 |
| dsh-mobile-plugin | 3 |
| dsh-onebot-qq | 3 |
| dsh-ops | 6 |
| dsh-pet | 23 |
| dsh-plugin-wallpaper-engine | 2 |
| dsh-prime-memory | 2 |
| dsh-remote | 0 |
| dsh-session-superagent | 2 |
| dsh-token-diet | 5 |
| dsh-whale-widget | 1 |
| dsh-windows-mcp | 0 |
| dshmarket | 8 |
| michengai__dsh-archive-manager | 3 |
| michengai__dsh-codex-ui | 6 |
| michengai__dsh-skills-manager | 1 |
| tencent-connect__dsh-qqbot | 0 |
| xmanrui__dsh-im | 4 |
