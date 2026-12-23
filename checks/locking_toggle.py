"""Exhaustive check of the locking 2-toggle made of six doors (see ../OPEN_QUESTIONS.md).

A border is ('H', x, y) for the lower side of cell (x, y), or ('V', x, y) for its left side.
A door is (threshold, border that it swings onto, cell that it opens into). Run: python3 locking_toggle.py
"""
from collections import deque
STEP = {'L': (-1, 0), 'R': (1, 0), 'D': (0, -1), 'U': (0, 1)}
def bd(c,d):
    x,y=c
    return {'L':('V',x,y),'R':('V',x+1,y),'D':('H',x,y),'U':('H',x,y+1)}[d]
def sides(b):
    k,x,y=b
    return ((x-1,y),(x,y)) if k=='V' else ((x,y-1),(x,y))
def other(b,c):
    p,q=sides(b); return q if p==c else p
def walls(n,m,openb):
    W={('H',x,y) for x in range(n) for y in range(m+1)}|{('V',x,y) for x in range(n+1) for y in range(m)}
    return W-set(openb)
def astep(p,s):
    if s==0 and p=='a': return ('b',1)
    if s==0 and p=='d': return ('g',2)
    if s==1 and p=='b': return ('a',0)
    if s==2 and p=='g': return ('d',0)
def areach(p,s):
    seen={(p,s)}; cur=(p,s)
    while (n:=astep(*cur)) and n not in seen: seen.add(n); cur=n
    return seen
def reach(W,D,ports,acts,p,o):
    n=len(D); inv={v:k for k,v in ports.items()}
    def occ(o,b,skip=-1): return any((D[i][1] if o>>i&1 else D[i][0])==b for i in range(n) if i!=skip)
    seen={(ports[p],o)}; q=deque(seen)
    while q:
        c,o=q.popleft(); nx=[]
        for d,(dx,dy) in STEP.items():
            b=bd(c,d)
            if b not in W and not occ(o,b): nx.append(((c[0]+dx,c[1]+dy),o))
        for i,(t,w,e) in enumerate(D):
            if not o>>i&1:
                if not occ(o,w) and (('push' in acts and c==other(t,e)) or ('pull' in acts and c==e)): nx.append((c,o|1<<i))
            elif not occ(o,t,i):
                if ('push' in acts and w not in W and c==other(w,e)) or ('pull' in acts and c==e): nx.append((c,o&~(1<<i)))
        for z in nx:
            if z not in seen: seen.add(z); q.append(z)
    return {(inv[c],m) for c,m in seen if c in inv}
def check(name,W,D,ports,acts,init):
    # all masks reachable from init with the agent entering anywhere
    n=len(D); masks={init}; T={}; todo=[init]
    while todo:
        o=todo.pop()
        for p in ports:
            r=reach(W,D,ports,acts,p,o); T[p,o]=r|{(p,o)}
            for _,m in r:
                if m not in masks: masks.add(m); todo.append(m)
    def largest(rel,ok):
        while True:
            bad={x for x in rel if not ok(x,rel)}
            if not bad: return rel
            rel=rel-bad
    allr={(o,s) for o in masks for s in range(3)}
    R=largest(allr,lambda x,rel: all(any(p2==q and (m,s2) in rel for p2,s2 in areach(p,x[1])) for p in ports for q,m in T[p,x[0]]))
    Q=largest(allr,lambda x,rel: all(any(p2==q and (m,s2) in rel for p2,m in T[p,x[0]]) for p in ports for q,s2 in areach(p,x[1])))
    print(name,acts,'reachable door states',len(masks),'| floor <= toggle:',(init,0) in R,'| toggle <= floor:',(init,0) in Q)

op=[('V',1,5),('H',1,5),('V',1,4),('H',0,4),('V',1,3)]
up=[(('H',1,5),('V',1,5),(1,5)),(('V',1,4),('H',1,5),(1,4)),(('V',1,3),('H',0,3),(0,3))]
mb=lambda b:(b[0],b[1],(5-b[2]) if b[0]=='V' else 6-b[2])
W=walls(2,6,op+[mb(b) for b in op]); D=up+[(mb(t),mb(w),(e[0],5-e[1])) for t,w,e in up]
P={'a':(0,5),'b':(1,3),'d':(0,0),'g':(1,2)}
for acts in (('pull',),('push','pull')):
    check('all closed ',W,D,P,acts,0)
    D2=list(D); D2[5]=(D[5][0],('H',0,2),D[5][2]); W2=W
    check('control: second tunnel uses its own wall',W2,D2,P,acts,0)
    check('control: without the toggle doors       ',W,[D[2],D[5]],P,acts,0)
