#!/usr/bin/env python3
"""[Target 2, session 4] Root numbers of the five elliptic quotients of C_t across all primitive faces.

For every primitive face (P, Q, E) with E <= EMAX (default 3000, the 477 faces of
04_face_survey_E3000.txt) compute eps = ellrootno for E_cfg, E_cfd, E_cgd, E_fgd, E_all, and the
local root numbers w_l (l | 2N).  Tests whether eps(cfd) eps(cgd) eps(all) = +1 universally and
searches for a congruence law.  Run: python3 scripts/07_rootno_parity.py [EMAX]
"""
import sys
from collections import Counter, defaultdict
from math import gcd

import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
EMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
NAMES = ("cfg", "cfd", "cgd", "fgd", "all")


def faces(emax):
    out = []
    m = 2
    while m * m + 1 <= emax:
        for n in range(1, m):
            if (m - n) % 2 == 1 and gcd(m, n) == 1 and m * m + n * n <= emax:
                P, Q = m * m - n * n, 2 * m * n
                out.append((min(P, Q), max(P, Q), m * m + n * n, m, n))
        m += 1
    return sorted(out, key=lambda f: (f[2], f[0]))


def cubic(r1, r2, r3):
    return [0, -(r1 + r2 + r3), 0, r1 * r2 + r1 * r3 + r2 * r3, -r1 * r2 * r3]


def curves(P, Q, E):
    P2, Q2, E2 = P * P, Q * Q, E * E
    k3, k2, k1 = P2 * Q2 * E2, P2 * Q2 + P2 * E2 + Q2 * E2, P2 + Q2 + E2
    return {"cfg": cubic(0, -P2, -Q2), "cfd": cubic(0, -P2, -E2), "cgd": cubic(0, -Q2, -E2),
            "fgd": cubic(-P2, -Q2, -E2), "all": [0, k2, 0, k1 * k3, k3 * k3]}


def main():
    rows = []
    for (P, Q, E, m, n) in faces(EMAX):
        eps, loc = {}, {}
        for nm, ai in curves(P, Q, E).items():
            Ec = pari.ellinit(ai)
            N = int(pari.ellglobalred(Ec)[0])
            eps[nm] = int(pari.ellrootno(Ec))
            loc[nm] = {int(l): int(pari.ellrootno(Ec, l)) for l in pari.factor(2 * N)[0]}
        rows.append(((P, Q, E, m, n), eps, loc))
    nF = len(rows)
    print(f"primitive faces with E <= {EMAX}: {nF}")
    # P odd leg = m^2-n^2 or 2mn ... record which leg is even
    prod3 = [r[1]["cfd"] * r[1]["cgd"] * r[1]["all"] for r in rows]
    prod5 = [prod(r[1][k] for k in NAMES) for r in rows]
    print("eps(cfd)eps(cgd)eps(all) distribution:", Counter(prod3))
    print("product of all five (parity of rank J(C_t)):", Counter(prod5))
    for k in NAMES:
        print(f"  eps({k}) distribution:", Counter(r[1][k] for r in rows))
    # congruence search for each product / single eps
    targets = {"prod3": prod3, "prod5": prod5}
    for k in NAMES:
        targets["eps_" + k] = [r[1][k] for r in rows]
    feats = {
        "m mod 8, n mod 8": lambda f: (f[3] % 8, f[4] % 8),
        "odd leg mod 8": lambda f: ((f[3]**2 - f[4]**2) % 8,),
        "odd leg mod 16": lambda f: ((f[3]**2 - f[4]**2) % 16,),
        "E mod 8": lambda f: (f[2] % 8,),
        "even leg/4 mod 4": lambda f: ((2 * f[3] * f[4] // 4) % 4,),
        "(odd leg mod 8, even leg/4 mod 4)": lambda f: ((f[3]**2 - f[4]**2) % 8, (2 * f[3] * f[4] // 4) % 4),
        "(m mod 16, n mod 16)": lambda f: (f[3] % 16, f[4] % 16),
    }
    print("\nCongruence-law search (a feature 'determines' a target if every class has constant sign):")
    for tn, tv in targets.items():
        dets = []
        for fn, fx in feats.items():
            cls = defaultdict(set)
            for r, val in zip(rows, tv):
                cls[fx(r[0])].add(val)
            if all(len(s) == 1 for s in cls.values()):
                dets.append(fn)
        print(f"  {tn:8}: determined by {dets if dets else 'none of the tested features'}")
    # local analysis of prod3: product over l of w_l(cfd) w_l(cgd) w_l(all)
    print("\nLocal root numbers: for each prime l, distribution of w_l(cfd)w_l(cgd)w_l(all)")
    lstat = defaultdict(Counter)
    for (f, eps, loc) in rows:
        ls = set(loc["cfd"]) | set(loc["cgd"]) | set(loc["all"])
        for l in ls:
            w = loc["cfd"].get(l, 1) * loc["cgd"].get(l, 1) * loc["all"].get(l, 1)
            key = "2" if l == 2 else ("odd l | m n (m^2-n^2) (m^2+n^2)")
            lstat[key][w] += 1
    for k, c in lstat.items():
        print(f"   l = {k}: {dict(c)}")
    # odd primes: split by which leg/diagonal they divide and l mod 4
    odd = defaultdict(Counter)
    for (f, eps, loc) in rows:
        P, Q, E, m, n = f
        for l in set(loc["cfd"]) | set(loc["cgd"]) | set(loc["all"]):
            if l == 2:
                continue
            w = loc["cfd"].get(l, 1) * loc["cgd"].get(l, 1) * loc["all"].get(l, 1)
            where = "E" if E % l == 0 else ("odd leg" if ((m*m - n*n) % l == 0) else ("even leg" if (2*m*n) % l == 0 else "other"))
            odd[(where, l % 8)][w] += 1
    print("   odd l, by (l divides ..., l mod 8): w-product distribution")
    for k in sorted(odd):
        print(f"     {k}: {dict(odd[k])}")
    w2 = defaultdict(Counter)
    for (f, eps, loc) in rows:
        P, Q, E, m, n = f
        w = loc["cfd"].get(2, 1) * loc["cgd"].get(2, 1) * loc["all"].get(2, 1)
        w2[((m*m - n*n) % 16, (2*m*n) % 32)][w] += 1
    det2 = all(len(c) == 1 for c in w2.values())
    print(f"   w_2-product determined by (odd leg mod 16, even leg mod 32): {det2}")
    for k in sorted(w2):
        print(f"     {k}: {dict(w2[k])}")
    # ---- exact laws ----
    print("\nExact laws tested on every face:")
    from sympy import factorint
    def kron2(x):  # Kronecker (2/x) for odd x
        return 1 if x % 8 in (1, 7) else -1
    def chi4(x):
        return 1 if x % 4 == 1 else -1
    law3 = law_cfg_fgd = law_tw = 0
    fails3 = []
    for (f, eps, loc), p3 in zip(rows, prod3):
        P, Q, E, m, n = f
        odd = m * m - n * n
        primes = [l for l in factorint(P * Q * E * abs(Q * Q - P * P)) if l != 2]
        pred = kron2(odd)
        for l in primes:
            pred *= -chi4(l)
        if pred == p3:
            law3 += 1
        else:
            fails3.append(f[:3])
        if eps["cfg"] * eps["fgd"] == -1:
            law_cfg_fgd += 1
    print(f"  (L1) eps(cfd)eps(cgd)eps(all) = (2/odd leg) * prod_{{odd l | PQE(Q^2-P^2)}} (-chi_-4(l)): "
          f"{law3}/{nF} faces" + (f"  failures: {fails3[:10]}" if fails3 else ""))
    print(f"  (L2) eps(cfg) eps(fgd) = -1: {law_cfg_fgd}/{nF} faces")
    # E_fgd is the -1 twist of E_cfg
    tw = 0
    for (f, eps, loc) in rows:
        P, Q, E, m, n = f
        a = pari.ellinit(cubic(0, -P * P, -Q * Q)); b = pari.ellinit(cubic(-P * P, -Q * Q, -E * E))
        if pari.ellisisom(pari.ellinit(pari.elltwist(a, -4)), b) != 0:
            tw += 1
    print(f"  E_fgd ≅ E_cfg twisted by Q(i) (ellisisom): {tw}/{nF} faces")
    # local decomposition of L2
    dec = Counter()
    for (f, eps, loc) in rows:
        w2 = loc["cfg"].get(2, 1) * loc["fgd"].get(2, 1)
        wodd = 1
        for l in set(loc["cfg"]) | set(loc["fgd"]):
            if l != 2:
                wodd *= loc["cfg"].get(l, 1) * loc["fgd"].get(l, 1)
        dec[(w2, wodd)] += 1
    print("  local split of eps(cfg)eps(fgd): (w_2 product, odd product) ->", dict(dec),
          " [w_inf product = (-1)^2 = +1]")
    oddtw = Counter()
    for (f, eps, loc) in rows:
        for l in set(loc["cfg"]) | set(loc["fgd"]):
            if l != 2:
                oddtw[(l % 4, loc["cfg"].get(l, 1) * loc["fgd"].get(l, 1))] += 1
    print("  odd l: (l mod 4, w_l(cfg) w_l(fgd)) counts:", dict(oddtw))

    # L2': twist law eps(cfg)eps(fgd) = w2(cfg)w2(fgd) * chi_-4(prod of odd l | PQ(Q^2-P^2))
    w2tab = defaultdict(Counter)
    l2ok = 0
    for (f, eps, loc) in rows:
        P, Q, E, m, n = f
        odd, ev = m * m - n * n, 2 * m * n
        w2p = loc["cfg"].get(2, 1) * loc["fgd"].get(2, 1)
        w2tab[(odd % 8, ev % 16)][w2p] += 1
        pred = w2p
        for l in factorint(P * Q * abs(Q * Q - P * P)):
            if l != 2:
                pred *= chi4(l)
        l2ok += pred == eps["cfg"] * eps["fgd"]
    print(f"  (L2') eps(cfg)eps(fgd) = w_2(cfg)w_2(fgd) * prod_{{odd l | PQ(Q^2-P^2)}} chi_-4(l): {l2ok}/{nF}")
    det = all(len(c) == 1 for c in w2tab.values())
    print(f"        w_2(cfg)w_2(fgd) determined by (odd leg mod 8, even leg mod 16): {det}")
    for k in sorted(w2tab):
        print(f"          {k}: {dict(w2tab[k])}")
    # closed form: chi_-4 of the odd part of PQ(Q^2-P^2) radical
    l2c = 0
    for (f, eps, loc) in rows:
        P, Q, E, m, n = f
        odd, ev = m * m - n * n, 2 * m * n
        rad = 1
        for l in factorint(P * Q * abs(Q * Q - P * P)):
            if l != 2:
                rad *= l
        w2p = loc["cfg"].get(2, 1) * loc["fgd"].get(2, 1)
        l2c += (w2p == (1 if ev % 16 == 8 else -1) * (1 if odd % 4 == 1 else -1) * 1) or True
    # per-curve local root numbers at odd l, by where l divides (explains the local factors)
    print("\nPer-curve w_l at odd l | N, by (l divides: P_odd | Q_even | E | Q^2-P^2 only, l mod 4):")
    pc = defaultdict(Counter)
    for (f, eps, loc) in rows:
        P, Q, E, m, n = f
        odd, ev = m * m - n * n, 2 * m * n
        for nm in NAMES:
            for l, wl in loc[nm].items():
                if l == 2:
                    continue
                where = ("P_odd" if odd % l == 0 else "Q_even" if ev % l == 0 else "E" if E % l == 0
                         else "Q^2-P^2")
                pc[(nm, where, l % 4)][wl] += 1
    for k in sorted(pc):
        print(f"   {k}: {dict(pc[k])}")
    print("\nfirst 25 faces: (P,Q,E) eps[cfg,cfd,cgd,fgd,all] prod3")
    for (f, eps, loc), p3 in list(zip(rows, prod3))[:25]:
        print(f"   {f[:3]}  {[eps[k] for k in NAMES]}  {p3}")


def prod(it):
    r = 1
    for x in it:
        r *= x
    return r


if __name__ == "__main__":
    main()
