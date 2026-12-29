"""Counts and other numbers of the technical report, for all five implementations. Standard library only.
usage: python3 dhm_numbers.py > dhm_numbers.out"""
import json, os, re, statistics as st, sys
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(DATA, "meta"))
import meta

NAMES = ("hwOS", "OSTC4", "DecoTengu", "dive-deco", "Subsurface")
SETTINGS = [(30, 70), (30, 80), (40, 80), (20, 70), (30, 85), (50, 80), (40, 85)]
path = lambda *p: os.path.join(DATA, *p)

# Every loader returns {(GF-Low, GF-High, depth, bottom time): (total stop time, anchor or None)}, complete plans only.
def stop_table(fn): return {k: (v[0], v[1]) for k, v in meta.load(path("meta", fn)).items() if v[3] == "00"}
def hwos(fn): return {tuple(map(int, k.split())): tuple(v) for k, v in json.load(open(path("holes", fn))).items()}
def divedeco(fn): return {tuple(map(int, l.split()[:4])): (float(l.split()[4]), None) for l in open(path("dhm", "divedeco", fn))}
def decotengu(fn):  # the anchor is the first stop
    rows = [json.loads(l) for l in open(path("dhm", "decotengu", fn))]
    return {tuple(r[:4]): (sum(t for _, t in r[4]), max([d for d, _ in r[4]] or [0])) for r in rows if r[4] is not None}

BT = dict(zip(NAMES, (hwos("hw_gridA.json"), stop_table("ostc4d3_bt.txt"), decotengu("dt_bt_own.jsonl"), divedeco("dd_bt.txt"), stop_table("subsurface_bt.txt"))))
GL = dict(zip(NAMES, (hwos("hw_gridA_gl.json"), stop_table("ostc4d3_gl.txt"), decotengu("dt_gl_own.jsonl"), divedeco("dd_gl.txt"), stop_table("subsurface_gl.txt"))))


def reversals(R, lighter):
    """pairs, and the reversed ones as (reduction, lighter value, heavier value, key)"""
    P = [(R[lighter(k)][0] - v[0], R[lighter(k)], v, k) for k, v in R.items() if lighter(k) in R]
    return len(P), [p for p in P if p[0] > 1e-6]


COMPARE = {"bottom time +1 min": (BT, lambda k: (*k[:3], k[3] - 1)), "depth +3 m": (BT, lambda k: (k[0], k[1], k[2] - 3, k[3])),
           "GF-Low -5": (GL, lambda k: (k[0] + 5, *k[1:])), "GF-High -10": (GL, lambda k: (k[0], k[1] + 10, *k[2:]))}
if __name__ == "__main__":
    print("1. Main grid: reversals/pairs (share; largest, min) of total stop time")
    for lab, (S, f) in COMPARE.items():
        print(f"  {lab}"); N = 0
        for n in NAMES:
            p, x = reversals(S[n], f); N += p
            print(f"    {n}: {len(x)}/{p} ({100 * len(x) / p:.1f}%; {max([e[0] for e in x] or [0]):.2f})")
        print(f"    pairs together {N}")

    print("2. Bottom-time reversals: total stop time before the extra minute, and change of the anchor")
    total = short = 0
    for n in ("hwOS", "OSTC4", "DecoTengu"):
        _, x = reversals(*[COMPARE["bottom time +1 min"][0][n], COMPARE["bottom time +1 min"][1]]); s = [e[1][0] for e in x]
        k = sum(v <= 60 for v in s); total += len(x); short += k
        print(f"  {n}: min {min(s):.1f} median {st.median(s):.1f} max {max(s):.1f}; at most 60 min {k}/{len(x)}; anchor deeper by {sorted({round(e[2][1] - e[1][1], 1) for e in x})} m")
    print(f"  together {total}, at most 60 min {short}")

    miss = [(*g, D, T) for g in SETTINGS for D in range(18, 61, 3) for T in range(10, 91) if (*g, D, T) not in BT["hwOS"]]
    print(f"3. Incomplete hwOS plans on the bottom-time grid: {len(miss)}; depth {min(k[2] for k in miss)}-{max(k[2] for k in miss)} m; bottom time at least {min(k[3] for k in miss)} min")

    print("4. GF-Low 10 against 50: change of total stop time, dives with at least 10 min of stops at GF-Low 50")
    for n in NAMES:
        R = GL[n]; q = [100 * (R[(10, *k[1:])][0] / v[0] - 1) for k, v in R.items() if k[0] == 50 and v[0] >= 10 and (10, *k[1:]) in R]
        c = st.quantiles(q, n=4); print(f"  {n}: n {len(q)} median {c[1]:+.1f}% interquartile range {c[0]:+.1f} to {c[2]:+.1f}%")

    print("5. Second grid, bottom time +1 min: reversals/pairs (largest, min)")
    who = {"hw_prof": "hwOS", "o4_prof": "OSTC4", "ss_ml": "Subsurface"}
    S = {(who[m[1]], m[2]): (int(m[4]), int(m[3]), float(m[5])) for m in (re.match(r"(\S+) GF (\S+?):.*?pairs (\d+) reversals (\d+) max ([\d.]+)", l) for l in open(path("holes", "sq_single.out"))) if m[1] in who}
    for n, R in (("DecoTengu", decotengu("dt_b_own.jsonl")), ("dive-deco", divedeco("dd_b.txt"))):
        for a, b in ((30, 70), (55, 70), (55, 55), (70, 70)):
            p, x = reversals({k: v for k, v in R.items() if k[:2] == (a, b)}, lambda k: (*k[:3], k[3] - 1)); S[n, f"{a}/{b}"] = (len(x), p, max([e[0] for e in x] or [0]))
    for g in ("30/70", "55/70", "55/55", "70/70"):
        print(f"  {g}:", ", ".join(f"{n} {S[n, g][0]}/{S[n, g][1]} ({S[n, g][2]:.2f})" for n in NAMES))
    for lab, gs in (("single GF", ("55/55", "70/70")), ("55/70", ("55/70",))):
        print(f"  {lab} together: {sum(S[n, g][0] for n in NAMES for g in gs)}/{sum(S[n, g][1] for n in NAMES for g in gs)}")

    print("6. hwOS at 24 m (Figures 1 and 2)")
    for i, o in zip(open(path("dhm", "hw24_in.txt")), open(path("dhm", "hw24_profiles.txt"))):
        i, o = i.split(), o.split()
        if i[0] == "30" and i[4] in ("104", "105", "106", "107"): print(f"  GF 30/70, {i[4]} min: anchor {o[2]} m, stops {o[4]} min, first stop {o[5]} m")
