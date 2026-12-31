# 附录：测试

每章对应的完整测试文件如下。

## `test/01-effect.test.ts`

``` {.ts file=test/01-effect.test.ts}
<<test/imports>>

<<test/unload>>

<<test/manual>>

<<test/dispose-twice>>

<<test/disposed>>

<<test/error>>
```

## `test/02-order.test.ts`

``` {.ts file=test/02-order.test.ts}
import assert from 'node:assert/strict';
import { test } from 'node:test';

import { install } from '../src/02-order.ts';
import { Connection } from '../scenarios/connection.ts';

test('disposers of one plugin run in reverse registration order', async () => {
  const order: string[] = [];
  const ctx = install((ctx) => {
    ctx.effect(() => {
      order.push('first');
      return () => {
        order.push('undo-first');
      };
    });
    ctx.effect(() => {
      order.push('second');
      return () => {
        order.push('undo-second');
      };
    });
  });

  await ctx.dispose();
  assert.deepEqual(order, ['first', 'second', 'undo-second', 'undo-first']);
});

test('unsubscribe before closing the connection', async () => {
  const connection = new Connection();
  const ctx = install((ctx) => {
    ctx.effect(() => connection.connect());
    ctx.effect(() => connection.subscribe('tests'));
  });

  await ctx.dispose();
  assert.deepEqual(connection.log, [
    'connect',
    'subscribe tests',
    'unsubscribe tests',
    'close',
  ]);
  assert.equal(connection.connected, false);

  const closedConnection = new Connection();
  const close = closedConnection.connect();
  const unsubscribe = closedConnection.subscribe('tests');
  close();
  assert.throws(unsubscribe, /connection is closed/);
});

test('child and parent effects undo in one reverse order', async () => {
  const log: string[] = [];
  const app = install();
  const parent = app.plugin((ctx) => {
    ctx.effect(() => () => {
      log.push('parent: connection');
    });
    ctx.plugin((child) => {
      child.effect(() => () => {
        log.push('child: register');
      });
    });
    ctx.effect(() => () => {
      log.push('parent: subscription');
    });
  });
  assert.equal(parent.fiber.children.length, 1);

  await parent.dispose();
  assert.deepEqual(log, ['parent: subscription', 'child: register', 'parent: connection']);
  assert.equal(parent.fiber.children.length, 0);
  await app.dispose();
});

test('a generator effect undoes its yielded disposers in reverse order', async () => {
  const events: string[] = [];
  const ctx = install((ctx) => {
    ctx.effect(function* () {
      events.push('open');
      yield () => {
        events.push('close');
      };
      events.push('subscribe');
      yield () => {
        events.push('unsubscribe');
      };
    });
  });

  await ctx.dispose();
  assert.deepEqual(events, ['open', 'subscribe', 'unsubscribe', 'close']);
});
```

## `test/03-failure.test.ts`

``` {.ts file=test/03-failure.test.ts}
import assert from 'node:assert/strict';
import { test } from 'node:test';

import { install } from '../src/03-failure.ts';
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts';

test('already registered tools are undone when plugin initialization throws', () => {
  const tools = new ToolRegistry();

  assert.throws(
    () =>
      install((ctx) => {
        ctx.effect(() => tools.register(runTestsTool));
        throw new Error('missing config');
      }),
    /missing config/,
  );
  assert.deepEqual(tools.names(), []);
});

test('a generator effect undoes yielded steps when it throws midway', () => {
  const events: string[] = [];

  assert.throws(
    () =>
      install((ctx) => {
        ctx.effect(function* () {
          events.push('open');
          yield () => {
            events.push('close');
          };
          events.push('fail');
          throw new Error('boom');
        });
      }),
    /boom/,
  );
  assert.deepEqual(events, ['open', 'fail', 'close']);
});

test('when a later effect fails, earlier effects and completed steps of the failing effect are undone', () => {
  const events: string[] = [];

  assert.throws(
    () =>
      install((ctx) => {
        ctx.effect(function* () {
          events.push('open');
          yield () => {
            events.push('close');
          };
        });
        ctx.effect(function* () {
          events.push('subscribe');
          yield () => {
            events.push('unsubscribe');
          };
          throw new Error('late failure');
        });
      }),
    /late failure/,
  );
  assert.deepEqual(events, ['open', 'subscribe', 'unsubscribe', 'close']);
});

test('disposing during async rollback finishes rollback before dispose() resolves, so reinstall can proceed', async () => {
  const tools = new ToolRegistry();
  let releaseGate!: () => void;
  const gate = new Promise<void>((resolve) => {
    releaseGate = resolve;
  });
  const app = install();
  const bad = app.plugin((ctx) => {
    ctx.effect(() => tools.register(runTestsTool));
    ctx.effect(() => async () => {
      await gate;
    });
    throw new Error('init failed');
  });
  assert.deepEqual(tools.names(), ['run_tests']);

  const disposing = bad.dispose();
  assert.equal(bad.state, 'disposed');
  setTimeout(releaseGate, 5);
  await disposing;

  assert.deepEqual(tools.names(), []);
  assert.equal(
    app.runtime.errors.some((error) => error instanceof Error && error.message === 'init failed'),
    true,
  );
  app.plugin((ctx) => {
    ctx.effect(() => tools.register(runTestsTool));
  });
  assert.deepEqual(tools.names(), ['run_tests']);
  await app.dispose();
});

test('a generator yielding a non-function rolls back immediately', () => {
  const events: string[] = [];

  assert.throws(
    () =>
      install((ctx) => {
        ctx.effect(function* () {
          yield () => {
            events.push('close');
          };
          yield 'oops' as unknown as () => void;
        });
      }),
    /must yield disposers/,
  );
  assert.deepEqual(events, ['close']);
});
```

## `test/04-observe.test.ts`

``` {.ts file=test/04-observe.test.ts}
import assert from 'node:assert/strict';
import { test } from 'node:test';

import { install, type Context } from '../src/03-failure.ts';
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts';

test('internal ids differ after reinstall while the observable tool table is identical', async () => {
  const tools = new ToolRegistry();
  const plugin = {
    apply(ctx: Context) {
      ctx.effect(() => tools.register(runTestsTool));
    },
  };

  const app = install();
  const first = app.plugin(plugin);
  await app.settle();
  const before = { tools: tools.names(), state: first.state };

  await first.dispose();
  const empty = tools.names();

  const second = app.plugin(plugin);
  await app.settle();
  const after = { tools: tools.names(), state: second.state };

  assert.notEqual(first.id, second.id);
  assert.deepEqual(empty, []);
  assert.deepEqual(after, before);
  await app.dispose();
});
```

## `test/05-independence.test.ts`

``` {.ts file=test/05-independence.test.ts}
import assert from 'node:assert/strict';
import { test } from 'node:test';

import { install, type Context } from '../src/03-failure.ts';
import { Setting } from '../scenarios/settings.ts';
import type { Tool } from '../scenarios/tools.ts';
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts';

test('two plugins register tools in one table without affecting each other on uninstall', async () => {
  const tools = new ToolRegistry();
  const listFilesTool: Tool = { name: 'list_files', description: 'list files' };
  const app = install();

  const a = app.plugin((ctx) => {
    ctx.effect(() => tools.register(runTestsTool));
  });
  const b = app.plugin((ctx) => {
    ctx.effect(() => tools.register(listFilesTool));
  });

  assert.deepEqual(tools.names(), ['list_files', 'run_tests']);
  await a.dispose();
  assert.deepEqual(tools.names(), ['list_files']);
  await b.dispose();
  assert.deepEqual(tools.names(), []);
  await app.dispose();
});

test('an undo that restores an old value overwrites later changes; an undo by registration does not', async () => {
  let current = '$ ';
  const naive = (value: string) => (ctx: Context) => {
    ctx.effect(() => {
      const previous = current;
      current = value;
      return () => {
        current = previous;
      };
    });
  };

  const setting = new Setting<string>('$ ');
  const entry = (value: string) => (ctx: Context) => {
    ctx.effect(() => setting.register(value));
  };

  const naiveApp = install();
  const naiveA = naiveApp.plugin(naive('λ> '));
  naiveApp.plugin(naive('# '));
  assert.equal(current, '# ');
  await naiveA.dispose();
  assert.equal(current, '$ ');
  await naiveApp.dispose();
  assert.equal(current, 'λ> ');

  const entryApp = install();
  const entryA = entryApp.plugin(entry('λ> '));
  entryApp.plugin(entry('# '));
  await entryA.dispose();
  assert.equal(setting.get(), '# ');
  await entryApp.dispose();
  assert.equal(setting.get(), '$ ');
});

test('a plugin with a duplicate tool rolls back completely without affecting the earlier plugin', () => {
  const tools = new ToolRegistry();
  const app = install((ctx) => {
    ctx.effect(() => tools.register(runTestsTool));
  });

  assert.throws(
    () =>
      app.plugin((ctx) => {
        ctx.effect(() => tools.register({ name: 'list_files', description: 'list files' }));
        ctx.effect(() => tools.register(runTestsTool));
      }),
    /already registered/,
  );
  assert.deepEqual(tools.names(), ['run_tests']);
});
```

## `test/06-service.test.ts`

``` {.ts file=test/06-service.test.ts}
import assert from 'node:assert/strict';
import { test } from 'node:test';

import { install, type Context } from '../src/06-service.ts';
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts';

test('a plugin waits for missing dependencies and loads when the provider is ready', async () => {
  const tools = new ToolRegistry();
  const log: string[] = [];

  const provider = (ctx: Context) => {
    log.push('provider up');
    ctx.provide('tools', tools);
    ctx.effect(() => () => {
      log.push('provider down');
    });
  };
  const consumer = {
    inject: ['tools'],
    apply(ctx: Context) {
      log.push('consumer up');
      const registry = ctx.get('tools') as ToolRegistry;
      ctx.effect(() => registry.register(runTestsTool));
      ctx.effect(() => () => {
        log.push('consumer down');
      });
    },
  };

  const app = install();
  const consumerCtx = app.plugin(consumer);
  assert.equal(consumerCtx.state, 'waiting');
  assert.deepEqual(tools.names(), []);

  app.plugin(provider);
  await app.settle();
  assert.equal(consumerCtx.state, 'active');
  assert.deepEqual(tools.names(), ['run_tests']);
  assert.deepEqual(log, ['provider up', 'consumer up']);
  await app.dispose();
});

test('the consumer activates immediately when the provider loads first', async () => {
  const tools = new ToolRegistry();
  const app = install((ctx) => ctx.provide('tools', tools), {
    inject: ['tools'],
    apply(ctx) {
      const registry = ctx.get('tools') as ToolRegistry;
      ctx.effect(() => registry.register(runTestsTool));
    },
  });
  await app.settle();
  assert.deepEqual(tools.names(), ['run_tests']);
  await app.dispose();
});

test('two providers cannot provide the same service name', async () => {
  const first = new ToolRegistry();
  const second = new ToolRegistry();
  const app = install((ctx) => ctx.provide('tools', first));

  assert.throws(() => app.plugin((ctx) => ctx.provide('tools', second)), /already provided/);
  assert.equal(app.fiber.children.length, 1);
  assert.equal(app.runtime.fibers.size, 1);
  await app.dispose();
});
```

## `test/07-provider-swap.test.ts`

``` {.ts file=test/07-provider-swap.test.ts}
import assert from 'node:assert/strict';
import { test } from 'node:test';

import { install, type Context } from '../src/07-provider-swap.ts';
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts';

test('when the provider changes from A to B, the consumer deactivates and registers with B', async () => {
  const registryA = new ToolRegistry();
  const registryB = new ToolRegistry();
  const labelOf = (registry: ToolRegistry) => (registry === registryA ? 'A' : 'B');
  const log: string[] = [];

  const provider = (label: 'A' | 'B', registry: ToolRegistry) => (ctx: Context) => {
    log.push(`${label}:up`);
    ctx.provide('tools', registry);
    ctx.effect(() => () => {
      log.push(`${label}:down`);
    });
  };

  const consumer = {
    inject: ['tools'],
    apply(ctx: Context) {
      const registry = ctx.get('tools') as ToolRegistry;
      const label = labelOf(registry);
      log.push(`consumer:${label}:up`);
      ctx.effect(() => {
        const dispose = registry.register(runTestsTool);
        return () => {
          log.push(`unregister:${label}`);
          dispose();
        };
      });
      ctx.effect(() => () => {
        log.push(`consumer:${label}:down`);
      });
    },
  };

  const app = install();
  const a = app.plugin(provider('A', registryA));
  const consumerCtx = app.plugin(consumer);
  await app.settle();

  assert.equal(consumerCtx.state, 'active');
  assert.deepEqual(registryA.names(), ['run_tests']);
  assert.deepEqual(registryB.names(), []);

  await a.dispose();
  await app.settle();
  assert.equal(consumerCtx.state, 'waiting');
  assert.deepEqual(registryA.names(), []);
  assert.deepEqual(registryB.names(), []);

  app.plugin(provider('B', registryB));
  await app.settle();
  assert.equal(consumerCtx.state, 'active');
  assert.deepEqual(registryA.names(), []);
  assert.deepEqual(registryB.names(), ['run_tests']);

  assert.deepEqual(log, [
    'A:up',
    'consumer:A:up',
    'A:down',
    'consumer:A:down',
    'unregister:A',
    'B:up',
    'consumer:B:up',
  ]);
  await app.dispose();
});

test('the consumer stays enabled while waiting during a provider swap', async () => {
  const registryA = new ToolRegistry();
  const registryB = new ToolRegistry();
  const consumer = {
    inject: ['tools'],
    apply(ctx: Context) {
      const registry = ctx.get('tools') as ToolRegistry;
      ctx.effect(() => registry.register(runTestsTool));
    },
  };

  const app = install();
  const a = app.plugin((ctx) => ctx.provide('tools', registryA));
  const consumerCtx = app.plugin(consumer);
  await app.settle();
  await a.dispose();
  await app.settle();

  assert.equal(consumerCtx.state, 'waiting');
  assert.equal(consumerCtx.disposed, false);
  app.plugin((ctx) => ctx.provide('tools', registryB));
  await app.settle();
  assert.equal(consumerCtx.state, 'active');
  assert.deepEqual(registryB.names(), ['run_tests']);
  await app.dispose();
});

test('a system after provider replacement matches one that started with the new provider', async () => {
  const consumer = {
    inject: ['tools'],
    apply(ctx: Context) {
      const registry = ctx.get('tools') as ToolRegistry;
      ctx.effect(() => registry.register(runTestsTool));
    },
  };

  const oldRegistry = new ToolRegistry();
  const replacedRegistry = new ToolRegistry();
  const replacedApp = install();
  const oldProvider = replacedApp.plugin((ctx) => ctx.provide('tools', oldRegistry));
  const replacedConsumer = replacedApp.plugin(consumer);
  await replacedApp.settle();
  await oldProvider.dispose();
  replacedApp.plugin((ctx) => ctx.provide('tools', replacedRegistry));
  await replacedApp.settle();
  const replaced = {
    oldRegistry: oldRegistry.names(),
    newRegistry: replacedRegistry.names(),
    consumerState: replacedConsumer.state,
  };
  await replacedApp.dispose();

  const freshRegistry = new ToolRegistry();
  const freshApp = install();
  freshApp.plugin((ctx) => ctx.provide('tools', freshRegistry));
  const freshConsumer = freshApp.plugin(consumer);
  await freshApp.settle();
  const fresh = {
    newRegistry: freshRegistry.names(),
    consumerState: freshConsumer.state,
  };
  await freshApp.dispose();

  assert.deepEqual(replaced, {
    oldRegistry: [],
    newRegistry: ['run_tests'],
    consumerState: 'active',
  });
  assert.deepEqual(fresh, {
    newRegistry: replaced.newRegistry,
    consumerState: replaced.consumerState,
  });
});

test('a failed reactivation after provider replacement records one error and removes the child', async () => {
  const registryA = new ToolRegistry();
  const registryB = new ToolRegistry();
  let applies = 0;
  const consumer = {
    inject: ['tools'],
    apply(ctx: Context) {
      applies += 1;
      if (applies > 1) throw new Error('reload failed');
      ctx.effect(() => {});
    },
  };

  const app = install();
  const providerA = app.plugin((ctx) => ctx.provide('tools', registryA));
  const consumerCtx = app.plugin(consumer);
  await app.settle();
  assert.equal(consumerCtx.state, 'active');

  await providerA.dispose();
  app.plugin((ctx) => ctx.provide('tools', registryB));
  await app.settle();

  assert.equal(consumerCtx.state, 'failed');
  assert.equal(app.fiber.children.includes(consumerCtx.fiber), false);
  assert.equal(app.runtime.fibers.has(consumerCtx.fiber), false);
  assert.equal(
    app.runtime.errors.filter(
      (error) => error instanceof Error && error.message === 'reload failed',
    ).length,
    1,
  );
  await app.dispose();
});

test('installing a new provider during async consumer cleanup reactivates only once', async () => {
  const registryA = new ToolRegistry();
  const registryB = new ToolRegistry();
  let applies = 0;
  const consumer = {
    inject: ['tools'],
    apply(ctx: Context) {
      applies += 1;
      const registry = ctx.get('tools') as ToolRegistry;
      ctx.effect(() => {
        const dispose = registry.register(runTestsTool);
        return async () => {
          await new Promise((resolve) => setTimeout(resolve, 2));
          dispose();
        };
      });
    },
  };

  const app = install();
  const a = app.plugin((ctx) => ctx.provide('tools', registryA));
  const consumerCtx = app.plugin(consumer);
  await app.settle();

  const disposing = a.dispose();
  app.plugin((ctx) => ctx.provide('tools', registryB));
  await disposing;
  await app.settle();

  assert.equal(applies, 2);
  assert.equal(consumerCtx.state, 'active');
  assert.deepEqual(registryA.names(), []);
  assert.deepEqual(registryB.names(), ['run_tests']);
  assert.deepEqual(app.runtime.errors, []);
  await app.dispose();
});
```

## `test/08-exit-order.test.ts`

``` {.ts file=test/08-exit-order.test.ts}
import assert from 'node:assert/strict';
import { test } from 'node:test';

import { install } from '../src/08-exit-order.ts';

test('removing a provider waits for consumers before running the provider cleanup', async () => {
  const log: string[] = [];
  const db = { name: 'db' };
  const api = { name: 'api' };
  const app = install();

  const provider = app.plugin((ctx) => {
    log.push('DB:up');
    ctx.provide('db', db);
    ctx.effect(() => () => {
      log.push('DB:down');
    });
  });

  const c1 = app.plugin({
    inject: ['db'],
    apply(ctx) {
      log.push('C1:up');
      ctx.provide('api', api);
      ctx.effect(() => () => {
        log.push('C1:down');
        assert.equal(ctx.get('db'), db);
      });
    },
  });

  const c2 = app.plugin({
    inject: ['db'],
    apply(ctx) {
      log.push('C2:up');
      ctx.effect(() => () => {
        log.push('C2:down');
      });
    },
  });

  const c3 = app.plugin({
    inject: ['api'],
    apply(ctx) {
      log.push('C3:up');
      ctx.effect(() => () => {
        log.push('C3:down');
        assert.equal(ctx.get('api'), api);
      });
    },
  });

  await app.settle();
  assert.deepEqual(log, ['DB:up', 'C1:up', 'C2:up', 'C3:up']);

  await provider.dispose();
  await app.settle();

  const index = (event: string) => log.indexOf(event);
  assert.equal(index('C3:down') < index('C1:down'), true);
  assert.equal(index('C1:down') < index('DB:down'), true);
  assert.equal(index('C2:down') < index('DB:down'), true);
  assert.equal(c1.state, 'waiting');
  assert.equal(c2.state, 'waiting');
  assert.equal(c3.state, 'waiting');
  assert.deepEqual(app.runtime.errors, []);

  await app.dispose();
});

test('an async provider disposer waits for async consumer cleanup too', async () => {
  const log: string[] = [];
  const tick = () => new Promise<void>((resolve) => setTimeout(resolve, 1));
  const app = install();

  const provider = app.plugin((ctx) => {
    ctx.provide('db', {});
    ctx.effect(() => async () => {
      await tick();
      log.push('DB:closed');
    });
  });
  app.plugin({
    inject: ['db'],
    apply(ctx) {
      ctx.effect(() => async () => {
        await tick();
        log.push('C:flushed');
      });
    },
  });
  await app.settle();

  await provider.dispose();
  assert.deepEqual(log, ['C:flushed', 'DB:closed']);
  await app.dispose();
});
```

## `test/09-convergence.test.ts`

``` {.ts file=test/09-convergence.test.ts}
import assert from 'node:assert/strict';
import { test } from 'node:test';

import { install, type Plugin } from '../src/08-exit-order.ts';
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts';

function permutations<T>(items: T[]): T[][] {
  if (items.length <= 1) return [items.slice()];
  const result: T[][] = [];
  for (let index = 0; index < items.length; index++) {
    const rest = items.slice(0, index).concat(items.slice(index + 1));
    for (const suffix of permutations(rest)) result.push([items[index], ...suffix]);
  }
  return result;
}

test('installing the same plugins in any order yields the same observable state', async () => {
  const observations: unknown[] = [];

  for (const order of permutations([0, 1, 2])) {
    const tools = new ToolRegistry();
    const api = { tools };
    const providers: Plugin[] = [
      {
        name: 'tools',
        apply(ctx) {
          ctx.effect(() => tools.register(runTestsTool));
          ctx.provide('tools', tools);
        },
      },
      {
        name: 'api',
        inject: ['tools'],
        apply(ctx) {
          const registry = ctx.get('tools') as ToolRegistry;
          ctx.provide('api', { tools: registry });
        },
      },
      {
        name: 'list',
        inject: ['api'],
        apply(ctx) {
          const service = ctx.get('api') as typeof api;
          ctx.effect(() => service.tools.register({ name: 'list_files', description: 'list files' }));
        },
      },
    ];

    const app = install();
    for (const index of order) app.plugin(providers[index]);
    await app.settle();

    observations.push({
      order,
      tools: tools.names(),
      states: Object.fromEntries(app.fiber.children.map((fiber) => [fiber.name, fiber.state])),
    });
    await app.dispose();
  }

  const normalized = observations.map((entry) => {
    const { order: _order, ...rest } = entry as {
      order: number[];
      tools: string[];
      states: Record<string, string>;
    };
    return rest;
  });
  for (const entry of normalized) {
    assert.deepEqual(entry, normalized[0]);
  }
  assert.deepEqual(normalized[0], {
    tools: ['list_files', 'run_tests'],
    states: { tools: 'active', api: 'active', list: 'active' },
  });
});
```

## `test/10-async.test.ts`

``` {.ts file=test/10-async.test.ts}
import assert from 'node:assert/strict';
import { test } from 'node:test';

import { install, type Context, type Plugin } from '../src/10-async.ts';
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts';

const delay = (ms: number) => new Promise<void>((resolve) => setTimeout(resolve, ms));

test('an async plugin becomes active after loading', async () => {
  const tools = new ToolRegistry();
  const log: string[] = [];
  const slow = {
    inject: ['tools'],
    async apply(ctx: Context) {
      await delay(10);
      log.push('after await');
      ctx.effect(() => {
        const dispose = (ctx.get('tools') as ToolRegistry).register(runTestsTool);
        log.push('registered');
        return () => {
          log.push('unregistered');
          dispose();
        };
      });
    },
  };

  const app = install((ctx) => ctx.provide('tools', tools));
  const slowCtx = app.plugin(slow);
  assert.equal(slowCtx.state, 'loading');
  await app.settle();
  assert.equal(slowCtx.state, 'active');
  assert.deepEqual(tools.names(), ['run_tests']);
  assert.deepEqual(log, ['after await', 'registered']);
  await app.dispose();
  assert.deepEqual(log, ['after await', 'registered', 'unregistered']);
});

test('a provider leaving mid-load cancels old registration and the plugin reloads with the new provider', async () => {
  const registryA = new ToolRegistry();
  const registryB = new ToolRegistry();
  const log: string[] = [];
  let releaseGate!: () => void;
  const gate = new Promise<void>((resolve) => {
    releaseGate = resolve;
  });

  const slow = {
    inject: ['tools'],
    async apply(ctx: Context) {
      log.push('start load');
      await gate;
      const registry = ctx.get('tools') as ToolRegistry;
      ctx.effect(() => {
        const dispose = registry.register(runTestsTool);
        log.push('registered');
        return () => {
          log.push('unregistered');
          dispose();
        };
      });
    },
  };

  const app = install();
  const a = app.plugin((ctx) => ctx.provide('tools', registryA));
  const slowCtx = app.plugin(slow);
  assert.equal(slowCtx.state, 'loading');

  const disposing = a.dispose();
  assert.equal(slowCtx.state, 'loading');
  releaseGate();
  await disposing;
  await app.settle();
  assert.equal(slowCtx.state, 'waiting');
  assert.deepEqual(registryA.names(), []);
  assert.deepEqual(registryB.names(), []);
  assert.equal(log.includes('registered'), false);

  app.plugin((ctx) => ctx.provide('tools', registryB));
  await app.settle();
  assert.equal(slowCtx.state, 'active');
  assert.deepEqual(registryA.names(), []);
  assert.deepEqual(registryB.names(), ['run_tests']);
  assert.equal(log.filter((entry) => entry === 'registered').length, 1);
  assert.deepEqual(app.runtime.errors, []);
  await app.dispose();
});

test('a sync apply error with an async disposer does not throw from plugin() and ends failed after cleanup', async () => {
  let releaseGate!: () => void;
  const gate = new Promise<void>((resolve) => {
    releaseGate = resolve;
  });
  const app = install();
  const failingCtx = app.plugin((ctx) => {
    ctx.effect(() => async () => {
      await gate;
    });
    throw new Error('sync cleanup boom');
  });
  assert.equal(failingCtx.state, 'loading');

  releaseGate();
  await app.settle();
  assert.equal(failingCtx.state, 'failed');
  assert.equal(app.fiber.children.length, 0);
  assert.equal(app.runtime.fibers.size, 0);
  assert.equal(
    app.runtime.errors.filter(
      (error) => error instanceof Error && error.message === 'sync cleanup boom',
    ).length,
    1,
  );
  await app.dispose();
});

test('a failing async plugin rolls back and ends failed', async () => {
  const tools = new ToolRegistry();
  const failing = async (ctx: Context) => {
    await delay(5);
    ctx.effect(() => tools.register(runTestsTool));
    throw new Error('async boom');
  };

  const app = install();
  const failingCtx = app.plugin(failing);
  await app.settle();
  assert.equal(failingCtx.state, 'failed');
  assert.deepEqual(tools.names(), []);
  assert.equal(
    app.runtime.errors.some((error) => error instanceof Error && error.message === 'async boom'),
    true,
  );
  await app.dispose();
});

test('uninstalling A then installing B mid-load reloads only once after the stale load finishes', async () => {
  const registryA = new ToolRegistry();
  const registryB = new ToolRegistry();
  let releaseGate!: () => void;
  const gate = new Promise<void>((resolve) => {
    releaseGate = resolve;
  });
  let applies = 0;

  const slow = {
    inject: ['tools'],
    async apply(ctx: Context) {
      applies += 1;
      if (applies === 1) await gate;
      const registry = ctx.get('tools') as ToolRegistry;
      ctx.effect(() => registry.register(runTestsTool));
    },
  };

  const app = install();
  const a = app.plugin((ctx) => ctx.provide('tools', registryA));
  const slowCtx = app.plugin(slow);
  const disposing = a.dispose();
  app.plugin((ctx) => ctx.provide('tools', registryB));
  releaseGate();
  await disposing;
  await app.settle();

  assert.equal(applies, 2);
  assert.equal(slowCtx.state, 'active');
  assert.deepEqual(registryA.names(), []);
  assert.deepEqual(registryB.names(), ['run_tests']);
  assert.deepEqual(app.runtime.errors, []);
  await app.dispose();
});

test('a fiber disposed during async rollback stays disposed and still records the error', async () => {
  for (const kind of ['sync apply', 'async apply'] as const) {
    let releaseGate!: () => void;
    const gate = new Promise<void>((resolve) => {
      releaseGate = resolve;
    });
    const app = install();
    const failingCtx = app.plugin((ctx) => {
      const register = () =>
        ctx.effect(() => async () => {
          await gate;
        });
      if (kind === 'sync apply') {
        register();
        throw new Error(kind);
      }
      return delay(1).then(() => {
        register();
        throw new Error(kind);
      });
    });
    await delay(5);

    const disposing = failingCtx.dispose();
    releaseGate();
    await disposing;
    await app.settle();

    assert.equal(failingCtx.state, 'disposed', kind);
    assert.equal(app.fiber.children.length, 0, kind);
    assert.equal(
      app.runtime.errors.some((error) => error instanceof Error && error.message === kind),
      true,
      kind,
    );
    await app.dispose();
  }
});

test('a dependency change during async rollback does not reload the failed plugin', async () => {
  let releaseGate!: () => void;
  const gate = new Promise<void>((resolve) => {
    releaseGate = resolve;
  });
  const app = install();
  const provider = (ctx: Context) => {
    ctx.provide('tools', new ToolRegistry());
  };
  const oldProvider = app.plugin(provider);
  let runs = 0;
  const failing = app.plugin({
    inject: ['tools'],
    async apply(ctx: Context) {
      runs++;
      ctx.effect(() => async () => {
        await gate;
      });
      await delay(1);
      throw new Error('async failure');
    },
  });
  await delay(5);
  assert.equal(failing.state, 'loading');

  const swapping = oldProvider.dispose();
  app.plugin(provider);
  releaseGate();
  await swapping;
  await app.settle();

  assert.equal(failing.state, 'failed');
  assert.equal(runs, 1);
  await app.dispose();
});

function permutations<T>(items: T[]): T[][] {
  if (items.length <= 1) return [items.slice()];
  const result: T[][] = [];
  for (let index = 0; index < items.length; index++) {
    const rest = items.slice(0, index).concat(items.slice(index + 1));
    for (const suffix of permutations(rest)) result.push([items[index], ...suffix]);
  }
  return result;
}

test('async plugins installed in any order with random completion yield the same observable state', async () => {
  let seed = 20261228;
  const random = () => {
    seed = (seed * 1103515245 + 12345) % 2147483648;
    return seed / 2147483648;
  };
  const jitter = () => delay(Math.floor(random() * 5));
  const observations: unknown[] = [];

  for (let round = 0; round < 4; round++) {
    for (const order of permutations([0, 1, 2])) {
      const tools = new ToolRegistry();
      const plugins: Plugin[] = [
        {
          name: 'tools',
          async apply(ctx) {
            await jitter();
            ctx.effect(() => tools.register(runTestsTool));
            ctx.provide('tools', tools);
          },
        },
        {
          name: 'api',
          inject: ['tools'],
          async apply(ctx) {
            await jitter();
            ctx.provide('api', { tools: ctx.get('tools') });
          },
        },
        {
          name: 'list',
          inject: ['api'],
          async apply(ctx) {
            await jitter();
            const api = ctx.get('api') as { tools: ToolRegistry };
            ctx.effect(() => api.tools.register({ name: 'list_files', description: 'list files' }));
          },
        },
      ];

      const app = install();
      const contexts = order.map((index) => app.plugin(plugins[index]));
      if (round % 2 === 1) {
        await jitter();
        await contexts[order.indexOf(0)].dispose();
        app.plugin(plugins[0]);
      }
      await app.settle();

      observations.push({
        tools: tools.names(),
        states: Object.fromEntries(app.fiber.children.map((fiber) => [fiber.name, fiber.state])),
        errors: app.runtime.errors.length,
      });
      await app.dispose();
    }
  }

  for (const entry of observations) {
    assert.deepEqual(entry, {
      tools: ['list_files', 'run_tests'],
      states: { tools: 'active', api: 'active', list: 'active' },
      errors: 0,
    });
  }
});
```

## `test/11-child-fiber.test.ts`

``` {.ts file=test/11-child-fiber.test.ts}
import assert from 'node:assert/strict';
import { test } from 'node:test';

import { install, type Context } from '../src/11-child-fiber.ts';
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts';

test('a child fiber follows tools replacement while the outer connection stays intact', async () => {
  const registryA = new ToolRegistry();
  const registryB = new ToolRegistry();
  const log: string[] = [];
  let connections = 0;

  const outer = (ctx: Context) => {
    log.push('connect');
    ctx.effect(() => {
      connections += 1;
      return () => {
        connections -= 1;
        log.push('disconnect');
      };
    });
    ctx.inject(['tools'], (toolCtx) => {
      const registry = toolCtx.get('tools') as ToolRegistry;
      log.push('register:tool');
      toolCtx.effect(() => {
        const dispose = registry.register(runTestsTool);
        return () => {
          log.push('unregister:tool');
          dispose();
        };
      });
    });
  };

  const app = install();
  const a = app.plugin((ctx) => ctx.provide('tools', registryA));
  const outerCtx = app.plugin(outer);
  await app.settle();

  assert.equal(connections, 1);
  assert.deepEqual(registryA.names(), ['run_tests']);
  assert.deepEqual(log, ['connect', 'register:tool']);

  await a.dispose();
  await app.settle();
  assert.equal(connections, 1);
  assert.deepEqual(registryA.names(), []);
  assert.equal(log.includes('disconnect'), false);

  app.plugin((ctx) => ctx.provide('tools', registryB));
  await app.settle();
  assert.equal(connections, 1);
  assert.deepEqual(registryB.names(), ['run_tests']);
  assert.equal(log.filter((entry) => entry === 'connect').length, 1);

  await outerCtx.dispose();
  await app.settle();
  assert.equal(connections, 0);
  assert.deepEqual(registryB.names(), []);
  assert.deepEqual(log, [
    'connect',
    'register:tool',
    'unregister:tool',
    'register:tool',
    'unregister:tool',
    'disconnect',
  ]);
  await app.dispose();
});

test('when the parent exits, child fibers and parent effects clean up in reverse registration order', async () => {
  const log: string[] = [];
  const app = install();
  const parent = app.plugin((ctx) => {
    ctx.effect(() => () => {
      log.push('parent effect');
    });
    ctx.inject(['service'], (child) => {
      child.effect(() => () => {
        log.push('child effect');
      });
    });
    ctx.effect(() => () => {
      log.push('parent effect 2');
    });
  });
  app.plugin((ctx) => ctx.provide('service', true));
  await app.settle();
  assert.equal(parent.fiber.children[0].state, 'active');

  await parent.dispose();
  assert.deepEqual(log, ['parent effect 2', 'child effect', 'parent effect']);
  assert.equal(parent.fiber.children.length, 0);
  await app.dispose();
});

test('a parent fiber reactivated by dependency changes rebuilds its child fiber', async () => {
  const log: string[] = [];
  const app = install();
  const config = app.plugin((ctx) => ctx.provide('config', 'v1'));
  app.plugin((ctx) => ctx.provide('tools', true));
  app.plugin({
    inject: ['config'],
    apply(ctx) {
      const version = ctx.get('config');
      log.push(`parent:${version}`);
      ctx.inject(['tools'], (child) => {
        log.push(`child:${version}`);
        child.effect(() => () => {
          log.push(`child:${version}:down`);
        });
      });
    },
  });
  await app.settle();

  await config.dispose();
  app.plugin((ctx) => ctx.provide('config', 'v2'));
  await app.settle();

  assert.deepEqual(log, ['parent:v1', 'child:v1', 'child:v1:down', 'parent:v2', 'child:v2']);
  await app.dispose();
});
```

## `test/12-boundaries.test.ts`

``` {.ts file=test/12-boundaries.test.ts}
import assert from 'node:assert/strict';
import { test } from 'node:test';

import { install, type Context } from '../src/11-child-fiber.ts';
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts';

test('ctx.get reads only the current snapshot and does not reload the plugin on provider changes', async () => {
  const registryA = new ToolRegistry();
  const registryB = new ToolRegistry();

  const app = install();
  const a = app.plugin((ctx) => ctx.provide('tools', registryA));
  const consumerCtx = app.plugin({
    apply(ctx: Context) {
      const registry = ctx.get('tools') as ToolRegistry | undefined;
      if (registry) ctx.effect(() => registry.register(runTestsTool));
    },
  });
  await app.settle();
  assert.deepEqual(registryA.names(), ['run_tests']);

  await a.dispose();
  app.plugin((ctx) => ctx.provide('tools', registryB));
  await app.settle();

  assert.deepEqual(registryA.names(), ['run_tests']);
  assert.deepEqual(registryB.names(), []);
  assert.equal(consumerCtx.state, 'active');
  await app.dispose();
});

test('the runtime only calls disposers and cannot know if they close the right object', async () => {
  const log: string[] = [];
  const actual = {
    closed: false,
    close: () => {
      actual.closed = true;
      log.push('close:actual');
    },
  };
  const wrong = {
    closed: false,
    close: () => {
      wrong.closed = true;
      log.push('close:wrong');
    },
  };

  const ctx = install((ctx) => {
    ctx.effect(() => {
      log.push('open:actual');
      return () => wrong.close();
    });
  });
  await ctx.dispose();

  assert.deepEqual(log, ['open:actual', 'close:wrong']);
  assert.equal(actual.closed, false);
  assert.equal(wrong.closed, true);
});

test('mutually waiting cyclic dependencies stay waiting', async () => {
  const app = install(
    {
      inject: ['b'],
      apply(ctx) {
        ctx.provide('a', 1);
      },
    },
    {
      inject: ['a'],
      apply(ctx) {
        ctx.provide('b', 1);
      },
    },
  );
  await app.settle();

  assert.deepEqual(
    app.fiber.children.map((fiber) => fiber.state),
    ['waiting', 'waiting'],
  );
  await app.dispose();
});

test('an emitted message is an emission and uninstall cannot retract it', async () => {
  const sent: string[] = [];
  const ctx = install((ctx) => {
    ctx.effect(() => {
      sent.push('hello');
      return () => {};
    });
  });

  await ctx.dispose();
  assert.deepEqual(sent, ['hello']);
});

test('after a sync disposer throws, other disposers in the same cleanup still run', async () => {
  const log: string[] = [];
  const ctx = install((ctx) => {
    ctx.effect(() => () => {
      log.push('first');
    });
    ctx.effect(() => () => {
      log.push('second');
      throw new Error('cleanup failed');
    });
    ctx.effect(() => () => {
      log.push('third');
    });
  });

  await assert.rejects(async () => ctx.dispose(), /cleanup failed/);
  assert.deepEqual(log, ['third', 'second', 'first']);
  assert.equal(ctx.disposed, true);
});

test('after an async disposer rejects, other disposers in the same cleanup still run', async () => {
  const log: string[] = [];
  const ctx = install((ctx) => {
    ctx.effect(() => () => {
      log.push('first');
    });
    ctx.effect(() => async () => {
      log.push('second');
      throw new Error('async cleanup failed');
    });
    ctx.effect(() => () => {
      log.push('third');
    });
  });

  await assert.rejects(async () => ctx.dispose(), /async cleanup failed/);
  assert.deepEqual(log, ['third', 'second', 'first']);
  assert.equal(ctx.disposed, true);
});
```

## `test/13-dsh.test.ts`

``` {.ts file=test/13-dsh.test.ts}
import assert from 'node:assert/strict';
import { test } from 'node:test';

import { install, type Context } from '../src/11-child-fiber.ts';
import type { Tool } from '../scenarios/tools.ts';
import { ToolRegistry, runTestsTool } from '../scenarios/tools.ts';

test('replacing the tools provider at runtime keeps the session and serves tools from the new registry', async () => {
  const log: string[] = [];
  const registryA = new ToolRegistry();
  const registryB = new ToolRegistry();
  const sessionMessages: string[] = [];

  const session = (ctx: Context) => {
    log.push('session:start');
    ctx.effect(() => {
      sessionMessages.push('user: fix failing test');
      return () => {
        sessionMessages.length = 0;
        log.push('session:end');
      };
    });
  };

  const provider = (label: 'A' | 'B', registry: ToolRegistry) => (ctx: Context) => {
    log.push(`provider:${label}:start`);
    ctx.provide('tools', registry);
    ctx.effect(() => () => {
      log.push(`provider:${label}:stop`);
    });
  };

  const testRunnerPlugin = {
    inject: ['tools'],
    apply(ctx: Context) {
      const registry = ctx.get('tools') as ToolRegistry;
      const tool: Tool = {
        ...runTestsTool,
        run: () => {
          log.push('run_tests');
          return 'all tests passed';
        },
      };
      log.push('test-runner:register');
      ctx.effect(function* () {
        const dispose = registry.register(tool);
        yield () => {
          log.push('test-runner:unregister');
          dispose();
        };
      });
    },
  };

  const app = install();
  const sessionCtx = app.plugin(session);
  const providerA = app.plugin(provider('A', registryA));
  app.plugin(testRunnerPlugin);
  await app.settle();

  assert.deepEqual(registryA.names(), ['run_tests']);
  assert.equal(await registryA.get('run_tests')?.run?.(), 'all tests passed');

  await providerA.dispose();
  await app.settle();
  assert.equal(sessionCtx.state, 'active');
  assert.deepEqual(sessionMessages, ['user: fix failing test']);
  app.plugin(provider('B', registryB));
  await app.settle();

  assert.equal(sessionCtx.state, 'active');
  assert.deepEqual(sessionMessages, ['user: fix failing test']);
  assert.deepEqual(registryA.names(), []);
  assert.deepEqual(registryB.names(), ['run_tests']);
  assert.equal(await registryB.get('run_tests')?.run?.(), 'all tests passed');
  assert.deepEqual(log, [
    'session:start',
    'provider:A:start',
    'test-runner:register',
    'run_tests',
    'test-runner:unregister',
    'provider:A:stop',
    'provider:B:start',
    'test-runner:register',
    'run_tests',
  ]);

  await app.dispose();
  assert.equal(log.filter((entry) => entry === 'test-runner:unregister').length, 2);
  assert.equal(log.includes('session:end'), true);
  assert.deepEqual(sessionMessages, []);
});

test('replacing the provider during a tool call lets the old call finish, closes the old provider, then uses the new registry', async () => {
  const log: string[] = [];
  const registryA = new ToolRegistry();
  const registryB = new ToolRegistry();
  const gates: Array<() => void> = [];

  const provider = (label: 'A' | 'B', registry: ToolRegistry) => (ctx: Context) => {
    ctx.provide('tools', registry);
    ctx.effect(() => () => {
      log.push(`provider:${label}:stop`);
    });
  };

  const testRunnerPlugin = {
    inject: ['tools'],
    apply(ctx: Context) {
      const registry = ctx.get('tools') as ToolRegistry;
      const label = registry === registryA ? 'A' : 'B';
      const inflight = new Set<Promise<string>>();
      ctx.effect(function* () {
        const dispose = registry.register({
          ...runTestsTool,
          run: () => {
            log.push(`run:${label}:start`);
            const call = new Promise<void>((resolve) => gates.push(resolve)).then(() => {
              log.push(`run:${label}:done`);
              return 'all tests passed';
            });
            inflight.add(call);
            return call.finally(() => inflight.delete(call));
          },
        });
        yield async () => {
          dispose();
          log.push(`unregister:${label}`);
          await Promise.allSettled(inflight);
        };
      });
    },
  };

  const app = install();
  const providerA = app.plugin(provider('A', registryA));
  app.plugin(testRunnerPlugin);
  await app.settle();

  const oldCall = registryA.get('run_tests')!.run!();
  const swapping = providerA.dispose();
  assert.deepEqual(registryA.names(), []);
  assert.equal(log.includes('provider:A:stop'), false);

  gates.shift()!();
  assert.equal(await oldCall, 'all tests passed');
  await swapping;

  app.plugin(provider('B', registryB));
  await app.settle();
  const newCall = registryB.get('run_tests')!.run!();
  gates.shift()!();
  assert.equal(await newCall, 'all tests passed');

  assert.deepEqual(log, [
    'run:A:start',
    'unregister:A',
    'run:A:done',
    'provider:A:stop',
    'run:B:start',
    'run:B:done',
  ]);
  await app.dispose();
});
```
