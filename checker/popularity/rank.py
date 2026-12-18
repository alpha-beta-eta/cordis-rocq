# 合并四个来源 (npm、npmmirror、独立仓库的 star、推荐文章提及) 的排名, 写出 rows.json 并打印至少两个来源进前 40 的插件. 见 docs/audit/PLUGIN-AUDIT.md 第三部分.
import json
a=json.load(open('catalog/package/plugins.json',encoding='utf-8'))['plugins']
m=json.load(open('mirror.json'))
have={'cc-safety-net','deep-view','ds-harness-remote','dsh-agent-compare','dsh-connect-workbuddy','dsh-context','dsh-cost-meter','dsh-free-search','dsh-genui','dsh-image-gen','dsh-mnemon','dsh-mobile-plugin','dsh-onebot-qq','dsh-ops','dsh-pet','dsh-plugin-wallpaper-engine','dsh-prime-memory','dsh-remote','dsh-session-superagent','dsh-token-diet','dsh-whale-widget','dsh-windows-mcp','dshmarket','@michengai/dsh-archive-manager','@michengai/dsh-codex-ui','@michengai/dsh-skills-manager','@tencent-connect/dsh-qqbot','@xmanrui/dsh-im'}
# editorial mentions (articles that loaded), keyed by owner/repo-ish or npm
ed={'dsh-market/dsh-market':5,'zhu1090093659/dsh-web':5,'omdsh-dev/DSH-better-sidebar':5,'liustack/modlens':4,'omdsh-dev/dsh-genui':3,
'ccch1mneyyy/dsh-TUI':4,'NanmiCoder/dsh-agent-teams':4,'omdsh-dev/dsh-at-file':2,'Anionex/dsh-vision-toolkit':3,'bowenliang123/dsh-context':2,
'liustack/modsearch':2,'shaobeichen/dsh-pocket':2,'volcengine/OpenViking':2,'omdsh-dev/dsh-mnemon':2,'awesome-dsh-plugin/dsh-find-plugin':1,
'ysr666/dsh-vision-router':2,'elysia395/dsh-wallpaper-engine':2,'iasiv5/dsh-m':1,'xmanrui/dsh-im':1,'woniuniuniu/dsh-media-desk':1,'PC2005-cloud/dsh-pet':1,
'MeteorNOX/DeepSeek-Balance-Whale-Widget':1,'helloHub1212/dsh-windows-mcp':1,'kenryu42/cc-safety-net':1}
def repo(p): return p['url'].split('github.com/')[-1].split('/tree/')[0].strip('/')
def edc(p):
    r=repo(p); return max([v for k,v in ed.items() if r.lower().startswith(k.lower())] or [0])
rows=[]
seen=set()
for p in a:
    key=p['npm'] or repo(p)+('#'+p['url'].split('/tree/')[-1] if '/tree/' in p['url'] else '')
    if key in seen: continue
    seen.add(key)
    rows.append(dict(key=key,name=p['name'],owner=p['owner'],npm=p['npm'],repo=repo(p),sub='/tree/' in p['url'] or '#' in p['name'],
      nd=p['downloads'] or 0,md=m.get(p['npm'],0) if p['npm'] else 0,st=p['stars'] or 0,ed=edc(p),cat=p['category'],url=p['url']))
def rk(f,n):
    s=sorted(rows,key=lambda r:-f(r)); 
    for i,r in enumerate(s[:n]):
        if f(r)>0: r.setdefault('top',{})[n]=None
    return {id(r):i+1 for i,r in enumerate(s) if f(r)>0}
R={'npm':rk(lambda r:r['nd'],0),'mirror':rk(lambda r:r['md'],0),'stars':rk(lambda r:0 if r['sub'] else r['st'],0),'ed':rk(lambda r:r['ed'],0)}
N=40
for r in rows:
    r['ranks']={k:v.get(id(r)) for k,v in R.items()}
    r['hits']=sum(1 for k,v in r['ranks'].items() if v and (v<=N if k!='ed' else r['ed']>=2))
    r['have']=r['npm'] in have or r['name'] in have
json.dump(rows,open('rows.json','w',encoding='utf-8'),ensure_ascii=False)
sel=sorted([r for r in rows if r['hits']>=2],key=lambda r:(-r['hits'],min(v for v in r['ranks'].values() if v)))
for r in sel:
    rr=r['ranks']
    print(f"{'有' if r['have'] else '  '} hits={r['hits']} npm#{rr['npm']} mir#{rr['mirror']} ★#{rr['stars']} 文{r['ed']}  {r['key']:42} {r['repo']} nd={r['nd']} md={r['md']} st={r['st']}")
