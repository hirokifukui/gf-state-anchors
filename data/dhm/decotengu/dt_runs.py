# SPDX-License-Identifier: GPL-3.0-or-later
"""DecoTengu 0.14.1 as ZHL-16C-GF on the grids of the technical report, with its own anchor or with a constant anchor.

usage: python3 -O dt_runs.py <decotengu source dir> <anchor> <grid> <out.jsonl>
  anchor  own    unmodified program: the anchor is the first stop
          same   the replacement function below with the anchor set to the first stop (control: must equal "own")
          12 ... constant anchor in m
  grid    bt     main grid, bottom time and depth       gl  main grid, GF-Low and GF-High
          b      second grid                            eq  equal GF (control: the anchor has no effect)

The only change for a constant anchor is the reference depth in Engine._deco_stops, which assigns a GF to every stop. The search
for the first stop, the tissue calculation, the rule for leaving a stop and the one-minute stop length are the program's own.
_deco_stops is adapted from decotengu/engine.py (Artur Wroblewski, GPL-3.0-or-later).
"""
import json, sys
src, ANCHOR, grid, out = sys.argv[1:5]
sys.path.insert(0, src)
import decotengu
from decotengu.engine import Engine
from decotengu.model import ZH_L16C_GF

BAR_PER_M = 0.1


def deco_stops(self, step, stages):
    """(target depth, gas, time to the next stop, GF at the next stop), with the GF line drawn from the anchor to the surface"""
    lo, hi = self.model.gf_low, self.model.gf_high
    anchor = self._to_depth(step.abs_p) if ANCHOR == "same" else float(ANCHOR)
    time, abs_p = self._pressure_to_time(self._p3m, self.ascent_rate), step.abs_p
    for depth, gas in stages:
        for k in range(self._n_stops(abs_p, depth)):
            z = round(self._to_depth(abs_p - (k + 1) * self._p3m))
            yield depth, gas, time, hi + (lo - hi) * min(z, anchor) / anchor
        abs_p = depth


if ANCHOR != "own": Engine._deco_stops = deco_stops


def run(gl, gh, depth, bottom):
    e = decotengu.create()
    e.model = ZH_L16C_GF(); e.model.gf_low, e.model.gf_high = gl / 100, gh / 100
    e.surface_pressure, e._meter_to_bar, e._p3m = 1.0, BAR_PER_M, 3 * BAR_PER_M
    e.add_gas(0, 21); list(e.calculate(depth, bottom))
    return [(round(s.depth, 6), s.time) for s in e.deco_table]


SEVEN = [(30, 70), (30, 80), (40, 80), (20, 70), (30, 85), (50, 80), (40, 85)]
GRID = {"bt": [(a, b, D, T) for a, b in SEVEN for D in range(18, 61, 3) for T in range(10, 91)],
        "gl": [(a, b, D, T) for b in (70, 80, 90) for D in range(18, 61, 3) for T in range(10, 91, 10) for a in range(10, 51, 5)],
        "b": [(a, b, D, T) for a, b in ((30, 70), (55, 70), (55, 55), (70, 70)) for D in range(15, 55, 3) for T in range(5, 121)],
        "eq": [(a, a, D, T) for a in (50, 70, 85) for D in range(18, 61, 3) for T in range(10, 91, 5)]}
if __name__ == "__main__":
    e = decotengu.create(); e.model = ZH_L16C_GF()
    print("model", type(e.model).__name__, "| first compartment", e.model.N2_HALF_LIFE[0], "min | bar per m", BAR_PER_M,
          "| ascent, descent m/min", e.ascent_rate, e.descent_rate, "| anchor", ANCHOR, "| grid", grid, len(GRID[grid]))
    with open(out, "w") as f:
        for c in GRID[grid]:
            try: r = run(*c)
            except Exception as ex: r = None; print("error", c, type(ex).__name__, str(ex)[:60])
            f.write(json.dumps([*c, r]) + "\n")
