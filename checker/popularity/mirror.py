# 第 2 个来源: npmmirror 近 30 天下载量. 在工作目录下跑, 先把 dsh-plugin-catalog 解到 catalog/package/. 写出 mirror.json.
import json,urllib.request,concurrent.futures as cf,urllib.parse,sys
a=json.load(open('catalog/package/plugins.json',encoding='utf-8'))['plugins']
pk=sorted({p['npm'] for p in a if p['npm'] and ((p['downloads'] or 0)>=1500 or (p['stars'] or 0)>=200)})
print(len(pk),file=sys.stderr)
def get(n):
    u="https://registry.npmmirror.com/downloads/range/2026-11-05:2026-12-04/"+urllib.parse.quote(n,safe='@')
    for _ in range(3):
        try:
            d=json.load(urllib.request.urlopen(u,timeout=30)); return n,sum(x['downloads'] for x in d.get('downloads',[]))
        except Exception as e: err=str(e)
    return n,None
with cf.ThreadPoolExecutor(12) as ex: r=dict(ex.map(get,pk))
json.dump(r,open('mirror.json','w'),indent=0)
print(sum(v is None for v in r.values()),'failed',file=sys.stderr)
