# PC2005-cloud/dsh-pet

- 包：dsh-pet 0.4.9
- 提交到：https://github.com/PC2005-cloud/dsh-pet/issues
- 最新核对 (2026-12-06)：npm 0.4.12；源码 PC2005-cloud/dsh-pet@6703a88 (2026-12-05)，插件在仓库的 `dsh-pet/` 子目录

---

## Issue 1：内置语音实现只在第一次启用时登记，之后一直用第一次的 ctx；停用插件后也不注销

> 最新版核对：仍存在 (npm 0.4.12，源码 6703a88)。
> 已提交：https://github.com/PC2005-cloud/dsh-pet/issues/457 (2026-12-06)。
>
> 回复 (2026-12-07 核对)：**按 not planned 关闭** (12-07)，没有留言；之后的提交里没有相关改动。
>
> 复核 (2026-12-09)：由维护者 PC2005-cloud 本人关闭，时间线上没有关联的提交或 PR。main (`d789e63`) 的 `src/host/index.ts:135-148` 未变，4 个语音实现仍经 `ensure*` 只登记一次、不注销。同一写法还用在之后的余额服务商 (`ensureDeepseekAccountProvider` 等，`index.ts:128-131`) 和长期记忆 (`ensurePowerContextMemory`，闭包里同样带着 `ctx`) 上。正文里"多半会抛"的那一步已在 dsh vendored 的 Cordis 上核实 (`difftest/cordis/stale-ctx.mjs`)：插件停用后，经第一次的 ctx 读 inject 的服务抛 `cannot get required service "credentials" in inactive context`，再启用之后仍然抛。还没有在真实宿主上复现；被关的可能原因是正文写明"未实际运行"，复现步骤也要靠插日志才看得出。

**现象**

0.4.9 (到 0.4.12 仍然如此) 在 `apply` 里登记 4 个内置语音实现 (Edge TTS、DSH 语音识别、DeepSeek TTS、DeepSeek ASR)。它们写进模块级的注册表，插件停用时不注销；再启用时 `ensure*Provider` 看到注册表里已有同 id，就跳过。结果是：

- 插件停用后，这 4 个实现仍留在注册表里；
- 停用再启用之后，DeepSeek TTS/ASR 取密钥用的仍是**第一次启用时**那个 `ctx` 的 `ctx.credentials`，DSH 语音识别用的仍是第一次那份 `setup.optionalService`。那个 `ctx` 已经随第一次停用 dispose；按 Cordis 的服务解析，在已停用的 ctx 上取 inject 的服务多半会抛 `cannot get required service "credentials" in inactive context`，没有配独立 key 时 DeepSeek 语音就用不了。(因 inject 的服务重启而重跑时 apply 用的是同一个 ctx，这一条影响不到。)

读源码发现，未实际运行。

**复现**

1. 装上 dsh-pet，确认桌宠的 DeepSeek 语音可用。
2. 在插件管理里停用 dsh-pet，再启用。
3. 用 DeepSeek 语音朗读一句。按源码，这次调用走的是第一次启用时建的 `resolveDeepseekKey` 闭包，读的是已 dispose 的 `ctx.credentials`。在 `resolveDeepseekKey` 里打一行日志对比 `ctx` 与当前实例的 `ctx` 即可看出。

**原因**

`dsh-pet/src/host/index.ts:135-148` (0.4.12 `lib/index.js:11398-11409`)：

```ts
ensureEdgeProvider();
ensureDshSpeechProvider({ speechToText: () => setup.optionalService('speechToText') });
const resolveDeepseekKey = async (): Promise<string | undefined> => {
  ...
  const resolved = await ctx.credentials.resolve(credentialRef('DEEPSEEK_API_KEY'));
  return resolved?.value;
};
ensureDeepseekTtsProvider({ resolveKey: resolveDeepseekKey });
ensureDeepseekAsrProvider({ resolveKey: resolveDeepseekKey });
```

`ensure*` 都是"已有就跳过"，例如 `dsh-pet/src/host/voice/builtin-deepseek-tts.ts:58-61`：

```ts
export function ensureDeepseekTtsProvider(deps: { resolveKey: ResolveKey }): void {
  if (resolveVoice(limitedVoiceId(DEEPSEEK_TTS_PROVIDER_ID, VOICES[0].id))) return;
  registerVoiceProvider(createDeepseekTtsProvider(deps));
}
```

而注册表是模块级的 `Map` (`dsh-pet/src/host/voice/registry.ts:18`、`dsh-pet/src/host/voice/speech-registry.ts:11`)。宿主停用再启用插件时不会重新 import 模块，所以这张表跨启用存活，`registerVoiceProvider` 返回的注销函数又被丢弃了。

同一处还有 `setCityProvider(...)` (`dsh-pet/src/host/index.ts:100-103`，`dsh-pet/src/host/environment.ts:38`)，也是写模块级变量、没有逆；它每次启用都会覆盖，所以只是停用后残留一个读配置的闭包，影响小。

**建议修法**

`registerVoiceProvider` / `registerSpeechProvider` 已经返回"只删自己那条"的注销函数，直接交给 fiber 即可，不再需要 `ensure` 的跳过逻辑：

```ts
ctx.effect(() => registerVoiceProvider(EDGE_PROVIDER));
ctx.effect(() => registerSpeechProvider(createDshSpeechProvider({
  speechToText: () => setup.optionalService('speechToText'),
})));
ctx.effect(() => registerVoiceProvider(createDeepseekTtsProvider({ resolveKey: resolveDeepseekKey })));
ctx.effect(() => registerSpeechProvider(createDeepseekAsrProvider({ resolveKey: resolveDeepseekKey })));

ctx.effect(() => {
  setCityProvider(() => { ... });
  return () => setCityProvider(() => undefined);
});
```

这样每次启用登记的都是当前实例的闭包，停用时注销。若担心第三方插件先占了内置 id，可以在登记失败时让这次启用失败或明确打日志，而不是悄悄沿用别人的实现。

---

未写成 issue 的观察：

- 客户端猴补丁 `commandUi.candidates` (`dsh-pet/src/client/command-faces.ts:32-61`) 有还原，但只在"当前值仍是自己的补丁"时还原；若之后另有插件再包装同一方法，dsh-pet 卸载后它的包装会留在链里。目前没有看到别的插件这样做。
- 审计时怀疑卸载后残留一个计时器，在真实宿主上没有复现 (停用后计时器数回落，再启用不累积)，所以不写。
