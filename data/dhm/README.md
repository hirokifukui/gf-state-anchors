# Data of the technical report (version 1.1.0)

This directory holds what the technical report on state-dependent anchors adds to version 1.0.0. All stop times are total stop
times without travel. Paths are relative to `data/`.

| Item of the technical report | Output (script) |
|---|---|
| Table 1, Table S1; reversals, their stop times and the steps of the anchor; GF-Low 10 against 50; incomplete hwOS plans | `dhm/dhm_numbers.out`, parts 1-4 (`dhm/dhm_numbers.py`) |
| Table S6, list of the 123 bottom-time reversals | the schedules listed below; `reversals()` in `dhm/dhm_numbers.py` returns the rows |
| Table 1, single GF; Table S2, second grid | `dhm/dhm_numbers.out`, part 5 (hwOS, OSTC4 and Subsurface from `holes/sq_single.out`, whose DecoTengu lines are the ZHL-16B runs of version 1.0.0); GF-Low 50, 55, 60: `holes/sq_hw.log`, `holes/sq_o4.log`, `holes/sq_ss.log` |
| Table 2, Table S5, controls: constant anchor in DecoTengu | `dhm/decotengu/count.out` (`run_all.sh` re-runs the program and counts) |
| Table S3, multilevel and repetitive profiles | `holes/ml_ana.out` |
| Table S4, implementations against the model | `holes/impl_vs_model2.out` |
| Figures 1 and 2 | `dhm/figures.py` from `dhm/hw24_in.txt` (input) and `dhm/hw24_profiles.txt` (output of `drivers/build/hwos/hw_prof`) |
| No-stop times at 30/70 and 70/70 | `ndl/ana2.out` |
| Subsurface without its minimum anchor depth | `holes/ss_gridA_stock.out`, `holes/ss_gridA_nofloor.out` |
| Proved statements (Supplement 1) | `../lean/`, `../lean/audit_output.txt` |

Schedules read by `dhm_numbers.py`: hwOS `holes/hw_gridA.json`, `holes/hw_gridA_gl.json`; OSTC4 and Subsurface `meta/ostc4d3_*.txt`,
`meta/subsurface_*.txt`; DecoTengu `dhm/decotengu/dt_*_own.jsonl`; dive-deco `dhm/divedeco/dd_*.txt`.

All programs were run with a surface pressure of 1 bar and 10 m per bar, so depths are metres of sea water (msw).

**DecoTengu.** `decotengu/dt_runs.py` selects the program's ZHL-16C model and sets 0.1 bar/m. The default of DecoTengu 0.14.1, used for
`meta/decotengu_*.jsonl` and `holes/dt*` in version 1.0.0 and in the preprint, is ZHL-16B with 0.09985 bar/m; the preprint calls it ZHL-16C.
The counts differ slightly (bottom time 21 and 28 of 8,400; GF-Low 182 and 200 of 3,240), the conclusions do not.
`decotengu/dt_{bt,gl,b,eq}_{own,same,12,21,30}.jsonl`: one line per dive, `[GF-Low, GF-High, depth, bottom time, [[stop depth, minutes], ...]]`
(`null`: the program ended with an error). The docstring of `dt_runs.py` explains the grids and anchors.

**dive-deco.** `divedeco/dd_{bt,gl,b}.txt`: `GF-Low GF-High depth bottom_time total_stop_time time_to_surface`, written by
`drivers/divedeco/gridruns.rs`. The version 1.0.0 driver `gridpairs.rs` compares times to surface, which include travel; the counts are the same.
