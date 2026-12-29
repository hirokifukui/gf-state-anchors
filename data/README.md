# Data: which output backs which number

This table is for the preprint in `paper/`. For the technical report see `dhm/README.md`,
which also notes that the DecoTengu outputs listed here use the program's default model, ZHL-16B.

Run each script from its own directory. Scripts that run firmware either take the binary as an argument or read it from
`drivers/build/` (override with `GF_DRIVERS`); data are read from `data/` (override with `GF_DATA`). Each script writes its
output next to it (redirect the printed summary to the `.out` of the same name); outputs are committed. Build the binaries with
`bash ../drivers/build_all.sh`; `../drivers/README.md` maps each firmware-based item to its binary, input and script.

| Paper item | Outputs (scripts of the same name) |
|---|---|
| Table 2, grid A | hwOS `holes/hw_gridA.out`, `holes/hw_gridA_gl.out`; OSTC4, Subsurface and DecoTengu `meta/count_gridA.out` (from the stop tables `meta/ostc4d3_*.txt`, `meta/subsurface_*.txt`, `meta/decotengu_*.jsonl`; status-only criterion: a run counts if the planner completes it); dive-deco `holes/divedeco_gridA.out` |
| Table 2, multilevel rows; §4 multilevel paragraph | `holes/ml_ana.out` (from `holes/ml_suite_*.json`, written by `holes/ml_suite.py <binary>`) |
| §4 Subsurface floor ablation | `holes/ss_gridA_nofloor.out` vs `holes/ss_gridA_stock.out` (patch `../drivers/subsurface/nofloor.diff`) |
| Table 2, grid B | `holes/sq_single.out` (firmware: `holes/sq_single.py <binary>`; DecoTengu: `holes/dt_single.py`); GF_low 50-55-60: `holes/sq_*.log` (`holes/sq_suite.py <binary>`) |
| §3.1 altitude condition (g ≳ 0.13); §3.2 compartments 9-16 | `cert/aside_checks.out` |
| §3.5 trimix (145,679 states, 399/118,145, 6,228 and 6,372 holds, 0/1,260 pairs) | `holes/trimix_{fdown,grad,stay,real,switch,mono}.out` |
| §3.4 fixed-anchor forecasts under recomputation | `tc/tc_ref.out` (228/250), `cert/tc_aware.out` (recompute-aware forecast 250/250, shift identity 4,737/4,737) |
| §4 no-stop paragraph | `ndl/ana2.out` (`python3 ana2.py hwOS OSTC4 Subsurface`, from `ndl/ndlf_*.json` written by `ndl/ndl_fast.py <name>`) |
| §4 time consistency | `holes/tc_summary.out` from `meta2/*_timeconsistency.txt`; inputs `meta2/*_tc_in.txt` (`meta2/tc_inputs.sh`), replay check `meta2/tc_replay_check.txt` |
| §5, Figure 3 | `risk/risk_all.out` (reference scales, all pairs, strata, settings), `risk/risk_extra.out` (tie-tolerant counts; GF_high-only 30/70 vs 30/100), `risk/pairs_fix2.out` (fixed-anchor counterfactual; input `risk/pairs.json` from `risk/pairs.py`), `risk/pair_counts.out` (denominators), `risk/le1_check.out` (LE1 against Murphy et al. 2018, Table 5), `risk/tie_check.out` (near-tied pairs at a four times finer step), `risk/pdcs_main.out` (`python3 pdcs.py`; example no-stop profiles: PLBX3 2.7/2.0/1.2 %), `risk/reversed_range.out` (risk range of the reversed pairs), `risk/fig_yardstick.py` (writes `../../paper/figs/fig_yardstick.pdf`) |
| §6, Table 3, Figure 4 | `single/results_fraedrich_single.txt`, `single/fixed_anchor_nedu.txt`, `single/results_severity_rule.txt`, `risk/sev_risk2.out`; `figs/make_figs.py` writes Figures 2 and 4 into `data/figs/` (copy them to `paper/figs/`) |
| §7 wrapper | `holes/wrapper.out` |
| Limitations, implementation vs model | `holes/impl_vs_model2.out` |
| Appendix B margins | `holes/trimix_margin.out` |

Reference planner: `cert/model.py` (first-stop anchor, 3 m grid, whole minutes; `tc/model.py` is the same file).
Risk engine: `risk/pdcs.py` (reference) and `risk/pdcs_fast.py` (same equations, numba). `pdcs.profile()` normalises each
path before integration (zero-minute stops removed, consecutive ascent segments at the same rate merged), so the same
physical path always gives the same risk.

The fsw planner (`single/fraedrich.py`) uses bar throughout (33 fsw = 1 atm = 1.01325 bar). In its outputs "stop time" is
total stop time; Fraedrich's TDT adds travel at 30 fsw/min (the values in parentheses in Table 3).

Files in `data/` not named above are exploratory checks made during the work; no number in the paper depends on them.
