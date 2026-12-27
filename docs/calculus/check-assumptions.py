"""对一个构建里的每条 Theorem/Lemma/Corollary/Fact/Proposition/Remark:
Print Assumptions (用了哪些公理), 以及证明项开头的 lambda 里哪些前提没被用到 (Rocq 打印成 `_`).

用法 (先构建好):
  python docs/calculus/check-assumptions.py D:/cordis-rocq D:/cordis-rocq/_CoqProject out.json [只查的文件...]
  python docs/calculus/check-assumptions.py D:/cordis-rocq/errors D:/cordis-rocq/errors/_CoqProject out.json
结果写进 out.json ({"文件:名字": {"ax": [...], "unused": [...]}}), 末行打印条数.
只看证明项最外层 lambda 的直接未用; 经别的引理转手的前提要再跑一轮才看得出.
"""
import os,re,sys,subprocess,json
base=sys.argv[1]            # e.g. D:/cordis-rocq  or D:/cordis-rocq/errors
proj=sys.argv[2]            # _CoqProject path
out=sys.argv[3]
lines=open(proj,encoding='utf-8').read().split()
# load path args
args=[];files=[]
toks=open(proj,encoding='utf-8').read().split('\n')
for t in toks:
  t=t.strip()
  if t.startswith('-Q') or t.startswith('-R'):
    _,d,n=t.split(); args+=['-Q',os.path.normpath(os.path.join(base,d)),n]
  elif t.endswith('.v'): files.append(t)
kw=re.compile(r'^\s*(?:Local\s+|Global\s+)?(Theorem|Lemma|Corollary|Fact|Proposition|Remark)\s+([A-Za-z_][A-Za-z0-9_\']*)',re.M)
res={}
scratch=os.path.dirname(out)
only=sys.argv[4:]
for f in files:
  if only and f not in only: continue
  src=open(os.path.join(base,f),encoding='utf-8').read()
  # strip comments roughly
  s2=re.sub(r'\(\*.*?\*\)','',src,flags=re.S)
  names=[];stack=[]
  for line in s2.split('\n'):
    mm=re.match(r'\s*Module\s+(?:Type\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*\.',line)
    if mm: stack.append(mm.group(1)); continue
    me=re.match(r'\s*End\s+([A-Za-z_][A-Za-z0-9_]*)\s*\.',line)
    if me and stack and stack[-1]==me.group(1): stack.pop(); continue
    mk=kw.match(line)
    if mk: names.append('.'.join(stack+[mk.group(2)]))
  if not names: continue
  # module path
  d=None
  for i in range(0,len(args),3):
    root=args[i+1]; lib=args[i+2]
    full=os.path.normpath(os.path.join(base,f))
    if full.startswith(root+os.sep):
      mod=lib+'.'+os.path.relpath(full,root)[:-2].replace(os.sep,'.'); d=root
  body=['Require '+mod+'.','Set Printing Depth 40.','Set Printing Width 200.']
  for n in names:
    body.append('Print Assumptions %s.%s.'%(mod,n))
    body.append('Print %s.%s.'%(mod,n))
  tf=os.path.join(d,'_scan.v')
  open(tf,'w',encoding='utf-8',newline='').write('\n'.join(body)+'\n')
  r=subprocess.run(['coqc']+args+[tf],capture_output=True,text=True,encoding='utf-8',errors='replace')
  for x in os.listdir(d):
    if x.startswith('_scan'): os.remove(os.path.join(d,x))
  txt=r.stdout
  if r.returncode: print('ERR',f,r.stderr[-500:]); continue
  # split per name: assumptions then print. Assumption output starts with "Closed under" or "Axioms:"
  segs=re.split(r'(?m)^(?=Closed under the global context|Axioms:)',txt)
  segs=[s for s in segs if s.strip()]
  if len(segs)!=len(names): print('SEGMISMATCH',f,len(segs),len(names))
  for n,s in zip(names,segs):
    ax=None
    if s.startswith('Axioms:'):
      ax=re.findall(r'(?m)^(\S+) :',s.split('\n\n')[0])
    m=re.search(r'(?ms)^\S+ =\s*\n?(fun .*)',s)
    unused=[]
    if m:
      t=m.group(1); depth=0; i=3; hdr=None
      while i<len(t)-1:
        c=t[i]
        if c in '([{': depth+=1
        elif c in ')]}': depth-=1
        elif depth==0 and t.startswith('=>',i): hdr=t[:i]; break
        i+=1
      if hdr:
        unused=re.findall(r'\(_ : ([^()]*(?:\([^()]*\)[^()]*)*)\)',hdr)
        unused=[' '.join(u.split()) for u in unused]
    res[f+':'+n]={'ax':ax,'unused':unused}
json.dump(res,open(out,'w',encoding='utf-8'),ensure_ascii=False,indent=0)
print(len(res),'theorems;',sum(1 for v in res.values() if v['ax']),'with axioms;',sum(1 for v in res.values() if v['unused']),'with unused binders')
