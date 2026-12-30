"""Figures 1 and 2 of the technical report. usage: python3 figures.py [outdir]  (matplotlib)"""
import os, sys
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = sys.argv[1] if len(sys.argv) > 1 else HERE
plt.rcParams.update({"font.family": "Arial", "font.size": 10, "axes.spines.top": False, "axes.spines.right": False})
rows = [(i.split(), o.split()) for i, o in zip(open(os.path.join(HERE, "hw24_in.txt")), open(os.path.join(HERE, "hw24_profiles.txt")))]
S = {g: {int(i[4]): (float(o[4]), float(o[2])) for i, o in rows if i[0] == g} for g in ("30", "55")}
f, a = plt.subplots(figsize=(5.6, 3.7))
for g, lab, c, m in (("30", "GF 30/70", "#1f4e9c", "o"), ("55", "GF 55/70", "#c55a11", "s")):
    a.plot(list(S[g]), [v[0] for v in S[g].values()], color=c, marker=m, ms=3.5, lw=1.4); a.text(120.6, S[g][120][0], lab, color=c, va="center")
for t, xy in ((105, (96.2, 156)), (106, (107.6, 116))):
    a.annotate(f"{t} min:\n{S['30'][t][0]:.0f} min of stops", (t, S["30"][t][0]), xy, arrowprops=dict(arrowstyle="-", lw=.7))
a.set(xlabel="Bottom time (minutes)", ylabel="Total stop time (minutes)", xlim=(91, 126)); f.tight_layout(); f.savefig(os.path.join(OUT, "Figure_1.png"), dpi=300)
f, a = plt.subplots(figsize=(5.6, 3.7)); gf = lambda z, A: 70 - 40 * min(z, A) / A
for t, c, ls, dx, ha in ((105, "#1f4e9c", "-", -1, "right"), (106, "#c55a11", "--", 1, "left")):
    A = S["30"][t][1]; a.plot([gf(z, A) for z in (0, A, 18)], [0, A, 18], color=c, ls=ls, lw=1.6, label=f"Anchor {A:.0f} msw ({t} min)")
    for z in (3, 6, 9): a.plot(gf(z, A), z, "o", color=c, ms=4); a.text(gf(z, A) + dx, z, f"{gf(z, A):.0f}%", ha=ha, va="center", color=c)
a.set(xlabel="Permitted gradient factor (%)", ylabel="Depth (msw)", xlim=(25, 75), ylim=(18, 0), yticks=range(0, 19, 3)); a.legend(frameon=False, loc="lower right")
f.tight_layout(); f.savefig(os.path.join(OUT, "Figure_2.png"), dpi=300)
