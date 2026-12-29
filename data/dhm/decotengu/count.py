"""Controls, reversals and change of stop time for the runs of dt_runs.py. Standard library only. usage: python3 count.py > count.out"""
import json, os, statistics as st
os.chdir(os.path.dirname(os.path.abspath(__file__)))
ARMS = ("12", "21", "30")


def load(grid, arm):
    """(GF-Low, GF-High, depth, bottom time) -> stop table; plans that ended with an error are left out"""
    return {tuple(r[:4]): [tuple(s) for s in r[4]] for r in map(json.loads, open(f"dt_{grid}_{arm}.jsonl")) if r[4] is not None}


R = {(g, a): load(g, a) for g in ("bt", "gl", "b", "eq") for a in ("own", "same", *ARMS)}
total = lambda s: sum(t for _, t in s)


def reversals(T, lighter):
    e = [(total(T[lighter(k)]) - total(v), k) for k, v in T.items() if lighter(k) in T]
    x = [d for d, _ in e if d > 1e-6]
    return f"{len(x)}/{len(e)}" + (f" ({max(x):.0f})" if x else "")


print("Plans that ended with an error:", {f"{g} {a}": sum(json.loads(l)[4] is None for l in open(f"dt_{g}_{a}.jsonl")) for g, a in R if any(json.loads(l)[4] is None for l in open(f"dt_{g}_{a}.jsonl"))})
print("Control 1. Replacement function with the anchor at the first stop: stop tables equal to the unmodified program")
for g in ("bt", "gl", "b", "eq"):
    a, b = R[g, "own"], R[g, "same"]; print(f"  {g}: {sum(a[k] == b.get(k) for k in a)}/{len(a)}")
print("Control 2. Equal GF (50/50, 70/70, 85/85), constant anchor: stop tables equal to the unmodified program")
for A in ARMS: print(f"  {A} m: {sum(R['eq', 'own'][k] == R['eq', A].get(k) for k in R['eq', 'own'])}/{len(R['eq', 'own'])}")
print("First stops equal to the unmodified program, main grids:", {A: sum(R[g, "own"][k][:1] == [] == R[g, A][k][:1] or (R[g, "own"][k] and R[g, A][k] and R[g, "own"][k][0][0] == R[g, A][k][0][0]) for g in ("bt", "gl") for k in R[g, "own"]) for A in ARMS},
      "of", len(R["bt", "own"]) + len(R["gl", "own"]))
print("Reversals/pairs (largest, min)")
for A in ("own", *ARMS):
    print(f"  anchor {'first stop' if A == 'own' else A + ' m'}: bottom time +1", reversals(R["bt", A], lambda k: (*k[:3], k[3] - 1)), "| depth +3", reversals(R["bt", A], lambda k: (k[0], k[1], k[2] - 3, k[3])),
          "| GF-Low -5", reversals(R["gl", A], lambda k: (k[0] + 5, *k[1:])), "| GF-High -10", reversals(R["gl", A], lambda k: (k[0], k[1] + 10, *k[2:])))
print("Second grid, bottom time +1")
for A in ("own", *ARMS):
    print(f"  anchor {'first stop' if A == 'own' else A + ' m'}:", {f"{a}/{b}": reversals({k: v for k, v in R["b", A].items() if k[:2] == (a, b)}, lambda k: (*k[:3], k[3] - 1)) for a, b in ((30, 70), (55, 70), (55, 55), (70, 70))})
print("Change of total stop time against the unmodified program, bottom-time grid, dives with at least 10 min of stops")
for A in ARMS:
    q = [100 * (total(R["bt", A][k]) / total(v) - 1) for k, v in R["bt", "own"].items() if total(v) >= 10]
    c = st.quantiles(q, n=4); print(f"  {A} m: n {len(q)} median {c[1]:+.1f}% interquartile range {c[0]:+.1f} to {c[2]:+.1f}%")
