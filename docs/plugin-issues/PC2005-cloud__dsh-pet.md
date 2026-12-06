# PC2005-cloud/dsh-pet

- 包：dsh-pet 0.4.9
- 提交到：https://github.com/PC2005-cloud/dsh-pet/issues
- 提交前：确认最新版是否仍有此问题 (审计用的是 0.4.9，2026-11-23)。

---

## Issue 1：内置语音实现只在第一次启用时登记，之后一直用第一次的 ctx；停用插件后也不注销

**现象**

0.4.9 在 `apply` 里登记 4 个内置语音实现 (Edge TTS、DSH 语音识别、DeepSeek TTS、DeepSeek ASR)。它们写进模块级的注册表，插件停用时不注销；再启用时 `ensure*Provider` 看到注册表里已有同 id，就跳过。结果是：

- 插件停用后，这 4 个实现仍留在注册表里；
- 再启用 (或因 `credentials`、`llm` 等 inject 的服务重启而重跑) 之后，DeepSeek TTS/ASR 取密钥用的仍是**第一次启用时**那个 `ctx` 的 `ctx.credentials`，DSH 语音识别用的仍是第一次那份 `setup.optionalService`。那个 `ctx` 已经随第一次停用 dispose，取服务时拿到的是旧实例还是抛错，取决于宿主。

读源码发现，未实际运行。

**复现**

1. 装上 dsh-pet，确认桌宠的 DeepSeek 语音可用。
2. 在插件管理里停用 dsh-pet，再启用。
3. 用 DeepSeek 语音朗读一句。按源码，这次调用走的是第一次启用时建的 `resolveDeepseekKey` 闭包，读的是已 dispose 的 `ctx.credentials`。在 `resolveDeepseekKey` 里打一行日志对比 `ctx` 与当前实例的 `ctx` 即可看出。

**原因**

`src/host/index.ts:114-127` (`lib/index.js:10411-10421`)：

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

`ensure*` 都是"已有就跳过"，例如 `src/host/voice/builtin-deepseek-tts.ts:58-61`：

```ts
export function ensureDeepseekTtsProvider(deps: { resolveKey: ResolveKey }): void {
  if (resolveVoice(limitedVoiceId(DEEPSEEK_TTS_PROVIDER_ID, VOICES[0].id))) return;
  registerVoiceProvider(createDeepseekTtsProvider(deps));
}
```

而注册表是模块级的 `Map` (`src/host/voice/registry.ts:18`、`src/host/voice/speech-registry.ts:11`)。宿主停用再启用插件时不会重新 import 模块，所以这张表跨启用存活，`registerVoiceProvider` 返回的注销函数又被丢弃了。

同一处还有 `setCityProvider(...)` (`src/host/index.ts:86`，`src/host/environment.ts:38`)，也是写模块级变量、没有逆；它每次启用都会覆盖，所以只是停用后残留一个读配置的闭包，影响小。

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

- 客户端猴补丁 `commandUi.candidates` (`src/client/command-faces.ts:32-61`) 有还原，但只在"当前值仍是自己的补丁"时还原；若之后另有插件再包装同一方法，dsh-pet 卸载后它的包装会留在链里。目前没有看到别的插件这样做。
- 审计时怀疑卸载后残留一个计时器，在真实宿主上没有复现 (停用后计时器数回落，再启用不累积)，所以不写。
