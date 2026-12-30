#!/usr/bin/env python3
"""Generates SymNets/Data3..5.lean from realizations.txt (untrusted: Lean checks everything)."""
import sys
from fractions import Fraction as Fr
from itertools import permutations, combinations
def masks(name): return [sum(1<<int(ch)-1 for ch in t) for t in name.split(",")] if name!="empty" else []
bits=lambda s:bin(s).count("1")
def q(x): 
    x=Fr(x); return str(x) if x>=0 and x.denominator==1 else "(%s)"%x
def lst(l): return "["+", ".join(l)+"]"
def solve(A,b):
    m=len(A);M=[r[:]+[c] for r,c in zip(A,b)]
    for i in range(m):
        p=next((r for r in range(i,m) if M[r][i]!=0),None)
        if p is None: return None
        M[i],M[p]=M[p],M[i]
        for k in range(m):
            if k!=i and M[k][i]!=0:
                f=M[k][i]/M[i][i]; M[k]=[a-f*c for a,c in zip(M[k],M[i])]
    return [M[i][m]/M[i][i] for i in range(m)]
def ldl(A):
    """A = sum d_k l_k l_k' ; returns (d,l) or a vector v with v'Av<=0"""
    m=len(A);A=[r[:] for r in A];d=[];L=[]
    T=[[Fr(int(i==j)) for j in range(m)] for i in range(m)]  # rows: current congruence
    for k in range(m):
        if A[k][k]<=0: return None,T[k]
        l=[Fr(0)]*k+[A[k][j]/A[k][k] for j in range(k,m)]
        d.append(A[k][k]);L.append(l)
        for i in range(k+1,m):
            f=A[i][k]/A[k][k]
            A[i]=[a-f*b for a,b in zip(A[i],A[k])]
            T[i]=[a-f*b for a,b in zip(T[i],T[k])]
        for i in range(k+1,m): A[k][i]=Fr(0)
    return (d,L),None
def main(n,out):
    N=1<<n
    rows=[l.split() for l in open(sys.argv[1]) if l.strip() and l.split()[0]==str(n)]
    cls=[masks(r[2]) for r in rows]
    perms=list(permutations(range(n)))
    pm=[[sum(1<<p[i] for i in range(n) if s>>i&1) for s in range(N)] for p in perms]
    # patterns
    pats={}
    def add(sup,txt):
        c=sum(1<<s for s in set(sup)); pats.setdefault(c,txt)
    for a in range(1,N):
        for b in range(1,N):
            if a!=b and a&b==a: add((a,b),f".sub {a} {b}")
    for i,j in combinations(range(n),2):
        for k in range(n):
            if k in(i,j): continue
            for t in range(N):
                if t>>i&1 and t>>j&1 and not t>>k&1:
                    a,b=1<<i|1<<k,1<<j|1<<k; add((a,b,t),f".r1 {a} {b} {t} {i} {j} {k}")
    S=lambda x,i:x>>i&1
    for a,b,c in permutations(range(n),3):
        r=[i for i in range(n) if i not in(a,b,c)]
        for u in range(1<<len(r)):
            P=sum(1<<r[i] for i in range(len(r)) if u>>i&1)
            p,qq,rr=P|1<<a|1<<b,P|1<<a|1<<c,P|1<<b|1<<c
            add((p,qq,rr),f".r2i {p} {qq} {rr} {a} {b} {c}")
    for a,b in permutations(range(n),2):
        rest=[i for i in range(n) if i not in(a,b)]
        for e in [None]+rest:
            P=0 if e is None else 1<<e
            r=[i for i in rest if i!=e]
            for u in range(1,1<<len(r)):
                C=sum(1<<r[i] for i in range(len(r)) if u>>i&1); c=next(i for i in range(n) if C>>i&1)
                p,qq,rr=P|1<<a|1<<b,P|1<<a|C,P|1<<b|C
                add((p,qq,rr),f".r2ii {p} {qq} {rr} {a} {b} {c}")
    p5={}
    if n==5:
        M=lambda s:sum(1<<int(c) for c in s)
        for nm,ss in [("r2iii",("012","034","1234")),("r4",("01","023","024","134")),("r5",("012","013","014","234")),("r6",("012","013","014","0234")),("r7",("01","023","024","1234"))]:
            for p,t in zip(perms,pm):
                m=[t[M(s)] for s in ss]; c=sum(1<<x for x in m)
                if c not in pats: p5.setdefault(c,f".{nm} "+" ".join(map(str,m))+" ![%s]"%", ".join(map(str,p)))
    # minimal patterns only (a superset pattern is useless)
    allc=sorted(list(pats)+list(p5),key=bits); keep=[]
    for c in allc:
        if not any(d&c==d for d in keep): keep.append(c)
    keep=set(keep); by=[[] for _ in range(N)]
    for c in sorted(keep): by[c.bit_length()-1].append(c)
    # search
    leaves=[]
    def go(k,m,cur):
        if k==0: leaves.append(cur); return
        go(k-1,m+1,cur); c2=cur|1<<m
        if all(p&c2!=p for p in by[m]): go(k-1,m+1,c2)
    go(N-1,1,0)
    code={}
    for k,l in enumerate(cls):
        for pi,t in enumerate(pm): code.setdefault(sum(1<<t[m] for m in l),(k,pi))
    sing=sum(1<<(1<<i) for i in range(n))
    for j in range(n): code.setdefault(sing&~(1<<(1<<j)),(len(cls),j))
    ann=[code[c] for c in leaves]     # KeyError = classification wrong
    print(n,"patterns",len(keep),"leaves",len(leaves),"classes",len(cls),file=sys.stderr)
    # certificates
    certs=[]
    for r,l in zip(rows,cls):
        D=int(r[3][2:]);c=[int(z) for z in r[4][2:].split(",")]
        C=[[0]*n for _ in range(n)]
        for (i,j),z in zip(combinations(range(n),2),c): C[i][j]=C[j][i]=z
        W=[[Fr(0) if i==j else Fr(C[i][j],D)-1 for j in range(n)] for i in range(n)]
        out_=[]
        for m in range(1,N):
            I=[i for i in range(n) if m>>i&1]
            A=[[Fr(int(i==j))-W[i][j] for j in I] for i in I]
            full=lambda v:lst([q(dict(zip(I,v)).get(i,0)) for i in range(n)])
            if m in l:
                x=solve(A,[Fr(1)]*len(I)); e=Fr(1)
                while True:
                    f,_=ldl([[A[i][j]-(e if i==j else 0) for j in range(len(I))] for i in range(len(I))])
                    if f: break
                    e/=2
                d=f[0]
                out_.append(f".st {full(x)} {q(e)} {lst([q(z) for z in d])} {lst([full(z) for z in f[1]])}")
                continue
            t=next((t for t in l if t&m in(t,m)),None)
            if t is not None: out_.append(f".cmp {t}"); continue
            f,v=ldl(A)
            if f is None: out_.append(f".neg {full(v)}")
            else: out_.append(f".bad {full(solve(A,[Fr(1)]*len(I)))}")
        certs.append((D,C,out_))
    w=out.write
    w(f"import SymNets.Cert\n\n/-! Generated by gen.py; everything here is checked by the kernel in the other files. -/\nnamespace SymNets.D{n}\n\n")
    w("def cls : List (List ℕ) := "+lst([str(l) for l in cls]).replace("], [","],\n  [")+"\n\n")
    w("def perms : List (Fin %d → Fin %d) := "%(n,n)+lst(["![%s]"%", ".join(map(str,p)) for p in perms]).replace("], ![","],\n  ![")+"\n\n")
    w("def pats : List (List ℕ) := "+lst([str(b) for b in by]).replace("], [","],\n  [")+"\n\n")
    g=[pats[c] for c in sorted(keep) if c in pats]
    w(f"def reasons : List (Pat {n}) := [\n  "+",\n  ".join(g)+"]\n\n")
    if n==5:
        w("def reasons5 : List Pat5 := [\n  "+",\n  ".join(p5[c] for c in sorted(keep) if c in p5)+"]\n\n")
    w("/-- leaves of the search: (class, permutation), or (number of classes, j) for R3 -/\n")
    w("def leaves : List (ℕ × ℕ) := [\n  "+",\n  ".join(", ".join(str(a) for a in ann[i:i+10]) for i in range(0,len(ann),10))+"]\n\n")
    w("/-- codes of the same leaves -/\ndef codes : List ℕ := [\n  "+",\n  ".join(", ".join(str(a) for a in leaves[i:i+10]) for i in range(0,len(leaves),10))+"]\n\n")
    w("def clsCodes : List ℕ := "+str([sum(1<<m for m in l) for l in cls])+"\n\n")
    for k,(D,C,o) in enumerate(certs):
        w(f"def net{k} : ℤ × List (List ℤ) := ({D}, {C})\n")
        w(f"def cert{k} : List Cert := [\n  "+",\n  ".join(o)+"]\n\n")
    w("def nets : List ((ℤ × List (List ℤ)) × List Cert) := [\n  "+",\n  ".join(f"(net{k}, cert{k})" for k in range(len(certs)))+"]\n\n")
    w("end SymNets.D%d\n"%n)
for n in (3,4,5):
    with open(f"SymNets/Data{n}.lean","w") as f: main(n,f)
