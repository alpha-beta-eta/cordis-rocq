# 按 npm 包名下载 latest 并解到 D:/dsh-plugins/<包名, @去掉, /换成__>/<版本>/package. 只解压, 不安装不运行.
import json,urllib.request,urllib.parse,os,tarfile,io,sys
root='D:/dsh-plugins'
def fetch(n):
    d=json.load(urllib.request.urlopen('https://registry.npmjs.org/'+urllib.parse.quote(n,safe='@'),timeout=60))
    lt=d['dist-tags']['latest']; v=d['versions'][lt]
    dirn=n.lstrip('@').replace('/','__')
    dest=os.path.join(root,dirn,lt)
    if os.path.isdir(dest): print('skip',n,lt); return v
    data=urllib.request.urlopen(v['dist']['tarball'],timeout=300).read()
    os.makedirs(dest)
    with tarfile.open(fileobj=io.BytesIO(data)) as t:
        t.extractall(dest,filter='data')
    sub=os.listdir(dest)
    if sub!=['package']: print('NOTE layout',n,sub)
    print('ok',n,lt,len(data)); return v
names=sys.argv[1:]
web=fetch('@linxin666/dsh-web-all') if '@linxin666/dsh-web-all' in names else None
if web: names+= [k for k in web.get('dependencies',{}) if k.startswith('@linxin666/')]
for n in dict.fromkeys(names):
    if n=='@linxin666/dsh-web-all': continue
    try: fetch(n)
    except Exception as e: print('FAIL',n,e)
