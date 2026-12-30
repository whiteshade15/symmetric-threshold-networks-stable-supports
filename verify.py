#!/usr/bin/env python3
"""Self-contained check (standard Python 3, exact arithmetic, no randomness).
Usage: python3 verify.py realizations.txt
Network: x' = -x + [W x + 1]_+, W symmetric, zero diagonal, W_ij = C_ij/D - 1 (i != j).
F(W) = supports of the strictly stable fixed points."""
import sys
from fractions import Fraction as Fr
from itertools import permutations, combinations

def stable_supports(W, n):
    """strictly stable supports; fails if a tie occurs"""
    F = []
    for s in range(1, 1 << n):
        S = [i for i in range(n) if s >> i & 1]; m = len(S)
        M = [[Fr(int(i == j)) - W[i][j] for j in S] + [Fr(1)] for i in S]   # (I - W_S) x = 1
        posdef = True
        for i in range(m):                    # pivots without permutation: all > 0 iff positive definite
            if M[i][i] <= 0:
                assert M[i][i] < 0, "tie (zero pivot)"
                posdef = False; break
            for k in range(m):
                if k != i:
                    f = M[k][i] / M[i][i]
                    M[k] = [a - f * b for a, b in zip(M[k], M[i])]
        if not posdef: continue
        x = [M[i][m] / M[i][i] for i in range(m)]
        ext = [1 + sum(W[k][S[j]] * x[j] for j in range(m)) for k in range(n) if not s >> k & 1]
        if min(x) < 0 or any(e > 0 for e in ext): continue
        assert min(x) > 0 and all(e < 0 for e in ext), "tie"
        F.append(s)
    return frozenset(F)

def strictly_copositive(B):
    """strict copositivity: the minimum of y'By over the simplex is computed from its critical points
    on the faces where the form is positive definite on the tangent space."""
    n = len(B); best = None
    for s in range(1, 1 << n):
        S = [i for i in range(n) if s >> i & 1]; m = len(S)
        # system B_S y = t 1, sum y = 1, reduced to y_1..y_{m-1}
        a = S[0]; r = m - 1
        M = [[B[S[i+1]][S[j+1]] - B[S[i+1]][a] - B[a][S[j+1]] + B[a][a] for j in range(r)] + [B[a][a] - B[S[i+1]][a]] for i in range(r)]
        ok = True
        for i in range(r):
            if M[i][i] <= 0: ok = False; break
            for k in range(r):
                if k != i:
                    f = M[k][i] / M[i][i]; M[k] = [p - f * q for p, q in zip(M[k], M[i])]
        if not ok: continue          # the minimum is then reached on a smaller face
        z = [M[i][r] / M[i][i] for i in range(r)]; y = [1 - sum(z)] + z
        if min(y) < 0: continue
        v = sum(B[S[i]][S[j]] * y[i] * y[j] for i in range(m) for j in range(m))
        best = v if best is None else min(best, v)
    return best > 0

if not __debug__: sys.exit("Do not run with -O: the checks are assert statements.")

bits = lambda s: bin(s).count("1")

# ---- impossibility rules of NOTE.md
def R1(F, n):   # {i,k},{j,k} and a support containing i and j
    P = [s for s in F if bits(s) == 2]
    return any(a & b and any(t & (a ^ b) == a ^ b for t in F) for a, b in combinations(P, 2))
def R2(F, n):   # P+A+B, P+A+C, P+B+C: the proved types
    for a, b, c in combinations(F, 3):
        P = a & b & c; X = [a & b & ~P, a & c & ~P, b & c & ~P]
        if min(X) == 0 or a | b | c != P | X[0] | X[1] | X[2]: continue
        if (P | X[0] | X[1], P | X[0] | X[2], P | X[1] | X[2]) != (a, b, c): continue
        t = sorted(map(bits, X)); p = bits(P)
        if t == [1, 1, 1] or (p <= 1 and t[:2] == [1, 1]) or (p == 0 and t == [1, 2, 2]): return True
    return False
def R3(F, n):   # n-1 singletons without the last one
    return len(F) == n - 1 and all(bits(s) == 1 for s in F)
def pattern(*sup):
    M = [sum(1 << int(c) - 1 for c in s) for s in sup]
    def test(F, n):
        if n != 5: return False
        F = set(F)
        return any(all(sum(1 << q[i] for i in range(5) if s >> i & 1) in F for s in M) for q in permutations(range(5)))
    return test
RULES = [("R1", R1), ("R2", R2), ("R3", R3), ("R4 {12,134,135,245}", pattern("12", "134", "135", "245")),
          ("R5 {123,124,125,345}", pattern("123", "124", "125", "345")),
          ("R6 {123,124,125,1345}", pattern("123", "124", "125", "1345")),
          ("R7 {12,134,135,2345}", pattern("12", "134", "135", "2345"))]

def main():
    # sanity check: W = 0 has one fixed point (full support); W = -2 off the diagonal: the n singletons
    assert stable_supports([[Fr(0)] * 3] * 3, 3) == {7}
    assert stable_supports([[Fr(0 if i == j else -2) for j in range(3)] for i in range(3)], 3) == {1, 2, 4}
    lines = [l.split() for l in open(sys.argv[1]) if l.strip()]
    for n in (3, 4, 5):
        S = 1 << n
        pm = [[sum(1 << q[i] for i in range(n) if s >> i & 1) for s in range(S)] for q in permutations(range(n))]
        canon = lambda F: min(tuple(sorted(p[s] for s in F)) for p in pm)
        classes = {()}; front = {()}
        while front:
            nx = {canon(F + (s,)) for F in front for s in range(1, S) if all(s & t not in (s, t) for t in F)}
            front = nx - classes; classes |= nx
        labelled_by_class = sum(len({tuple(sorted(p[s] for s in F)) for p in pm}) for F in classes)
        real, bounded = {}, set()
        for m, typ, name, D, C in lines:
            if int(m) != n: continue
            D = int(D[2:]); c = [int(z) for z in C[2:].split(",")]
            W = [[Fr(0)] * n for _ in range(n)]
            for (i, j), z in zip(combinations(range(n), 2), c): W[i][j] = W[j][i] = Fr(z, D) - 1
            F = stable_supports(W, n)
            assert F == {sum(1 << int(ch) - 1 for ch in t) for t in name.split(",") if name != "empty"}, (name, F)
            k = canon(tuple(F)); assert k not in real; real[k] = 1
            cop = strictly_copositive([[Fr(int(i == j)) - W[i][j] for j in range(n)] for i in range(n)])
            assert cop == (typ == "B"), name
            if cop: bounded.add(k)
        count = {}; 
        for F in classes:
            r = [name for name, f in RULES if f(F, n)]
            assert bool(r) != (F in real), (F, r)      # no conflict, no class without a status
            if r: count[r[0]] = count.get(r[0], 0) + 1
        nb = [F for F in real if F not in bounded]
        assert all(all(bits(s) == 1 for s in F) and len(F) < n for F in nb)
        rl = sum(len({tuple(sorted(p[s] for s in F)) for p in pm}) for F in real)
        bl = sum(len({tuple(sorted(p[s] for s in F)) for p in pm}) for F in bounded)
        print(f"n={n}: {len(classes)} classes of antichains ({labelled_by_class} labelled), empty one included; {len(real)} realizable ({rl} labelled), "
              f"{len(bounded)} of them by a bounded network ({bl} labelled); {len(classes)-len(real)} impossible")
        print("      first rule that applies:", ", ".join(f"{k}: {v}" for k, v in sorted(count.items())))
        print("      largest number of supports:", max(map(len, real)))
    print("OK")
main()
