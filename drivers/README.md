# Firmware harnesses

**One command:** `bash build_all.sh` (or `bash build_all.sh hwos ostc4` for a subset) fetches every upstream source at
the full commit SHA below, applies our patches and builds all binaries into `drivers/build/<code>/`. It was run from a
clean directory for this release. `build_all.sh` is the only supported build path.

## Representative check after building
```
$ printf '30 70 1 24 105\n30 70 1 24 106\n' | build/hwos/hw_prof
30 70 12 00 143 12
30 70 15 00 139 12          # one more minute at 24 m, 4 min less stop time (a reversal)
$ printf '30 70 1 24 105\n' | build/ostc4/o4_prof
30 70 1.200 00 152.167 12
$ printf '30 70 1 24 105\n' | build/subsurface/ss_ml
30 70 11.889 00 153.633333 12.00
```
Input lines: `gl gh n d1 t1 [d2 t2 ...]` (m, min); output: `gl gh anchor status total_stop_min first_stop_m`, status `00` = complete plan.

## Manifest: paper item -> binary -> input -> script -> output

Items, tables and sections are those of the preprint in `paper/`, whose DecoTengu runs use ZHL-16B. For the technical report see
`../data/dhm/README.md`.

Script and output paths in the table are relative to `data/`. Run each Python script from its own directory (for example
`count_gridA.py` from `data/meta/`, `ana2.py` from `data/ndl/`). Binaries are under `drivers/build/`; from a directory
two levels below the repository root (`data/holes/`, `data/ndl/`, `data/meta2/`) their prefix is `../../drivers/build/`.
Inputs written as `drivers/...` are relative to the repository root.

| Paper item | Binary | Input | Script | Output |
|---|---|---|---|---|
| Table 2, grid A, hwOS | `hwos/hw_prof` | generated in script | `holes/hw_gridA.py`, `holes/hw_gridA_gl.py` | `holes/hw_gridA.out`, `holes/hw_gridA_gl.out` |
| Table 2, grid A, OSTC4 (D3) stop tables | `ostc4/harness` | `drivers/gridA_bt_in.txt`, `drivers/gridA_gl_in.txt` | (stdout) | `meta/ostc4d3_bt.txt`, `meta/ostc4d3_gl.txt` |
| Table 2, grid A, OSTC4, Subsurface and DecoTengu counts | — | the stop tables | `meta/count_gridA.py` | `meta/count_gridA.out` |
| Table 2, grid A, Subsurface stop tables | `subsurface/ss_drv` | `drivers/gridA_bt_in.txt`, `drivers/gridA_gl_in.txt` (`D BT GFlo GFhi descent_rate`) | (stdout) | `meta/subsurface_*.txt` |
| §4 Subsurface floor ablation, unmodified code | `subsurface/ss_ml` | generated in script | from `data/holes/`: `python3 ss_gridA.py ../../drivers/build/subsurface/ss_ml stock` (stdout; also writes `ss_gridA_stock.json`) | `holes/ss_gridA_stock.out` |
| §4 Subsurface floor ablation | `subsurface/ss_ml_nofloor` | generated in script | from `data/holes/`: `python3 ss_gridA.py ../../drivers/build/subsurface/ss_ml_nofloor nofloor` (stdout; also writes `ss_gridA_nofloor.json`) | `holes/ss_gridA_nofloor.out` |
| Table 2, DecoTengu | `decotengu/decotengu-0.14.1` | generated | `meta/dt_grid2.py`, `meta/dt_gl.py` | `meta/decotengu_bt.jsonl`, `meta/decotengu_gl.jsonl` |
| Table 2, dive-deco | `divedeco` (cargo example `gridpairs`, run by `build_all.sh`) | generated | `divedeco/gridpairs.rs` | `drivers/build/divedeco_gridA.out`, committed as `holes/divedeco_gridA.out` |
| Grid B (Table 2) | `hw_prof`, `o4_prof`, `ss_ml`; DecoTengu | generated | `holes/sq_single.py <binary>`, `holes/dt_single.py`; GF_low 50-55-60: `holes/sq_suite.py <binary>` | `holes/sq_single.out`, `holes/sq_*.log` |
| Table 2 multilevel rows, §4 multilevel | `hw_prof`, `o4_prof`, `ss_ml` | generated | `holes/ml_suite.py <binary>`, then from `data/holes/`: `for j in ml_suite_*.json; do echo "== $j"; python3 ml_ana.py "$j"; done > ml_ana.out` | `holes/ml_suite_*.json`, `holes/ml_ana.out` |
| §4 no-stop paragraph | `hw_prof`, `o4_prof`, `ss_ml` | generated | `ndl/ndl_fast.py <hwOS|OSTC4|Subsurface>`, then `ndl/ana2.py hwOS OSTC4 Subsurface` | `ndl/ndlf_*.json`, `ndl/ana2.out` |
| §4 time consistency | `hwos/hw_tc`, `ostc4/tc` | `meta2/hwos_tc_in.txt`, `meta2/ostc4_tc_in.txt` (`D BT GFlo GFhi 20`, from `meta2/tc_inputs.sh`) | from `data/meta2/`: `../../drivers/build/hwos/hw_tc < hwos_tc_in.txt`, `../../drivers/build/ostc4/tc < ostc4_tc_in.txt`; then from `data/holes/`: `python3 tc_summary.py ../meta2` | `meta2/hwos_timeconsistency.txt`, `meta2/ostc4_timeconsistency.txt`, `holes/tc_summary.out` |
| §7 wrapper | `hw_prof`, DecoTengu | `meta/*` | `holes/wrapper.py` | `holes/wrapper.out` |
| Limitations, implementation vs model | `hw_prof`, `o4_prof`, `ss_ml` | generated | `holes/impl_vs_model2.py` | `holes/impl_vs_model2.out` |

The time-consistency case lists (491 hwOS, 1,785 OSTC4) are re-read from the stored outputs; the script that selected them is not included. A sampled replay (48 cases) reproduced the stored lines exactly (`meta2/tc_replay_check.txt`).

## Working-directory examples

From the repository root (these regenerate committed outputs; use a copy to compare):

```sh
(cd data/meta  && python3 count_gridA.py > count_gridA.out)
(cd data/ndl   && python3 ana2.py hwOS OSTC4 Subsurface > ana2.out)
(cd data/holes && python3 ss_gridA.py ../../drivers/build/subsurface/ss_ml stock > ss_gridA_stock.out)
(cd data/holes && python3 ss_gridA.py ../../drivers/build/subsurface/ss_ml_nofloor nofloor > ss_gridA_nofloor.out)
(cd data/holes && for j in ml_suite_*.json; do echo "== $j"; python3 ml_ana.py "$j"; done > ml_ana.out)
(cd data/meta2 && bash tc_inputs.sh)
(cd data/meta2 && ../../drivers/build/hwos/hw_tc < hwos_tc_in.txt > hwos_timeconsistency.txt)
(cd data/meta2 && ../../drivers/build/ostc4/tc < ostc4_tc_in.txt > ostc4_timeconsistency.txt)
(cd data/holes && python3 tc_summary.py ../meta2 > tc_summary.out)
```

Items that use no firmware binary (§3.4, §5, §6, Figures 3--4) are listed in `../data/README.md`.

Upstream sources are fetched at the pinned commits; only our harness files and patches are included here.
Build products go to `drivers/build/<code>/`, which the analysis scripts read (override with `GF_DRIVERS`).

| Code | Upstream | Commit |
|---|---|---|
| hwOS | https://github.com/mikeller/hwos_code | 794b0dcdad4779a13b51d0c1d19f72e5320747e7 |
| OSTC4 | https://github.com/mikeller/ostc4 | 28d8ed24c01237fbcbafd3b647a626f53c868211 |
| Subsurface | https://github.com/subsurface/subsurface | 22804ae12bb0789043c19654757fac32bee16cd0 |
| dive-deco | https://github.com/KG32/dive-deco | 7f70ce0feba1b907c8baa18d7f3227c5e57050fe |
| DecoTengu | PyPI `decotengu==0.14.1` (sdist unpacked to `build/decotengu/decotengu-0.14.1`) | 0.14.1 |

## Notes on the harnesses
- hwOS: `p2_deco_host.diff` changes three `memcpy` calls in `src/p2_deco.c` that copy a fixed 256 bytes, relying on the
  PIC memory layout, into one copy per array, so that the engine runs on a host; it also converts the file to LF line
  endings, which is why the diff lists every line. Nothing else in the engine is changed.
- OSTC4: built with the coefficient-table correction D3 (`ostc4/ostc4_D3_coefficients.patch`).
- Subsurface: the core is compiled unmodified (see `subsurface/NOTES.md`). `build_all.sh` makes three drivers:
  `ss_drv` (input `D BT GFlo GFhi descent_rate`, detailed stop table), `ss_ml` (input `gl gh n d1 t1 ...`, descent 18 m/min,
  the one-line output above) and `ss_ml_nofloor` (`ss_ml` with `nofloor.diff`, the one-constant ablation of Section 4: anchor floor 1.0 -> 0.0 bar).
- dive-deco: `build_all.sh` copies `divedeco/gridpairs.rs` and `divedeco/gridruns.rs` into the clone's `examples/` and runs them;
  `gridruns` writes the total stop times in `data/dhm/divedeco/dd_*.txt` (to `drivers/build/`).
- DecoTengu: `build_all.sh` downloads the sdist of `decotengu==0.14.1` and unpacks it to `build/decotengu/decotengu-0.14.1`.
