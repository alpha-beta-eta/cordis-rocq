"""检查 THEOREMS.md 中的每个 Rocq 名字都在所列文件里有定义 (或是 Record 的字段).

用法: python docs/calculus/check-theorems.py
有缺的就逐条列出, 以状态 1 退出.
"""
import os
import re
import sys

here = os.path.dirname(os.path.abspath(__file__))
theories = os.path.join(here, '..', '..', 'theories')
table = os.path.join(here, 'THEOREMS.md')

kw = (r'(?:Theorem|Lemma|Corollary|Fact|Proposition|Remark|Example|Definition|'
      r'Fixpoint|CoFixpoint|Inductive|CoInductive|Variant|Record|Structure|Class|'
      r'Instance|Let|Program\s+Definition)')

missing = 0
rows = 0
cache = {}
for line in open(table, encoding='utf-8'):
    cells = [c.strip() for c in line.strip().strip('|').split('|')]
    if len(cells) != 4 or not cells[0].startswith('`'):
        continue
    rows += 1
    label, _, names, files = cells
    names = re.findall(r'`([^`]+)`', names)
    files = re.findall(r'`([^`]+)`', files)
    text = ''
    for f in files:
        path = os.path.join(theories, f)
        if f not in cache:
            if not os.path.exists(path):
                print(f'{label}: 文件不存在 {f}')
                missing += 1
                cache[f] = ''
            else:
                cache[f] = open(path, encoding='utf-8').read()
        text += cache[f]
    for n in names:
        # 定义, 或 Record 的字段 (行首的 `名字 :`)
        if not (re.search(kw + r'\s+' + re.escape(n) + r'\b', text) or
                re.search(r'(?m)^\s*' + re.escape(n) + r'\s*:', text)):
            print(f'{label}: {n} 不在 {", ".join(files)} 中')
            missing += 1

print(f'{rows} 行, {missing} 处缺失')
sys.exit(1 if missing else 0)
