"""Grid tests of gadgets for real placement with squared or circular doors (see ../OPEN_QUESTIONS.md). A test, not a proof."""
# multiplication and addition gadgets built only from squared doors, or only from circular doors.
# rotor: threshold of length S, rotates about the midpoint of its threshold (at the origin).
import numpy as np, time, sys
def square(h,a,l,side):   # hinge point h, direction angle a, length l; the door area lies on the given side
    d=np.array([np.cos(a),np.sin(a)]); n=side*np.array([-d[1],d[0]]); return np.array([h,h+l*d,h+l*d+l*n,h+l*n])
def quarter(h,a,l,side,k=48):
    d=np.array([np.cos(a),np.sin(a)]); n=side*np.array([-d[1],d[0]])
    t=np.linspace(0,np.pi/2,k); return np.vstack([h[None],h+l*(np.cos(t)[:,None]*d+np.sin(t)[:,None]*n)])
def overlap(P,Q,eps=1e-9):  # interiors of convex polygons meet
    for A in (P,Q):
        e=np.roll(A,-1,0)-A; N=np.stack([-e[:,1],e[:,0]],1); N/=np.linalg.norm(N,axis=1)[:,None]
        p=P@N.T; q=Q@N.T
        if ((p.max(0)<=q.min(0)+eps)|(q.max(0)<=p.min(0)+eps)).any(): return False
    return True
S=10.0
def corner(shape,c,l):   # a door whose right angle is the lower right corner c; the area extends left and up
    return shape(np.array(c,float),np.pi/2,l,1)
def mult(shape,x,y,kind,extra=()):
    if kind=='>=': P=corner(shape,(1,x),3.0); Q=corner(shape,(-y,-1),1.5)    # P moves vertically, Q horizontally
    else:          P=corner(shape,(y,1),1.5 if y>=1.5 else 1.5); Q=corner(shape,(-1,-x),1.25)
    obs=[P,Q]+([square(np.array([-1.05,.8]),np.pi/2,1.0,1) if shape is square else quarter(np.array([-1.05,.8]),np.pi/2,1.0,1)] if kind=='<=' else [])
    if any(overlap(obs[i],obs[j]) for i in range(len(obs)) for j in range(i)): return 'blocked'
    ang=list(np.linspace(0,2*np.pi,241)[:-1])+[np.arctan(x),np.arctan(1/y)]
    for a in ang:
        for hs in (1,-1):              # hinge at either end is a fixed property of the door: test hs=1 only
            if hs==-1: continue
            d=np.array([np.cos(a),np.sin(a)]); R=shape(-hs*S/2*d,a if hs==1 else a+np.pi,S,-hs)
            if not any(overlap(R,o) for o in obs): return True
    return False
vals=np.arange(.5,4.01,.25); t0=time.time()
for name,shape in (('squared',square),('circular',quarter)):
    for kind in ('>=','<='):
        bad=[];n=0
        for x in vals:
            for y in vals:
                r=mult(shape,x,y,kind); n+=1
                want=(x*y>=1-1e-12) if kind=='>=' else (x*y<=1+1e-12)
                if r!=want: bad.append((x,y,r))
        print(f'{name:9} x*y {kind} 1: {n} pairs, wrong: {len(bad)}',bad[:4],f'{time.time()-t0:.0f}s',flush=True)
# addition x+y<=z : the free door F slides in both directions, X and Y are flat pushers, Z has a slanted side
def add(shape,x,y,z,sgn):
    # work with support values: F at (u,v); F right of X, above Y, and its upper right corner below the slanted side of Z
    L=3.0; F0=shape(np.array([L,L]),np.pi,L,1)         # right angle at the upper right corner (L,L), area left and down
    lo=F0.min(0); 
    # smallest legal position
    u,v=x-lo[0],y-lo[1]
    F=F0+[u,v]; X=square(np.array([x,-20.]),np.pi/2,60.,1); Y=square(np.array([-20.,y]),0,60.,-1)
    c=(z+2*L)/2; dz=np.array([1,-1])/2**.5; Z=(square if shape is square else quarter)(np.array([c,c])+0*dz,-np.pi/4,14.,1)
    Z2=(square if shape is square else quarter)(np.array([c,c]),3*np.pi/4,14.,-1)
    return not(overlap(F,X,1e-7) or overlap(F,Y,1e-7) or overlap(F,Z,1e-7) or overlap(F,Z2,1e-7))
for name,shape in (('squared',square),('circular',quarter)):
    bad=n=0
    for x in vals[::2]:
        for y in vals[::2]:
            for z in vals[::2]:
                n+=1; bad+= add(shape,x,y,z,1)!=(x+y<=z+1e-9)
    print(f'{name:9} x+y<=z: {n} triples, wrong: {bad}')
