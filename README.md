# gf-state-anchors — Lean proofs, firmware harnesses and data

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25033675.svg)](https://doi.org/10.5281/zenodo.25033675)

Companion archive for two texts by Hiroki Fukui (2026) on the anchor of the gradient-factor method: the preprint *Longer Dives,
Shorter Decompression: State-Dependent Anchors in Gradient-Factor Planning* (`paper/`) and a shorter technical report based on it.
Version 1.1.0 adds `data/dhm/` for the technical report; the proofs and earlier outputs are those of version 1.0.0.

Gradient factors (GF) tune the Bühlmann ZHL-16C model with two numbers, and dive computers attach GF_low to an anchor taken
from the first required stop, that is, from the diver's own tissue state. The preprint proves in Lean 4 when a finite-rate
staged planner orders its schedules with exposure and with the GF setting, shows that a state-dependent anchor breaks this
ordering, measures the reversals in five open-source implementations, and scores the reversed schedules with two
probabilistic DCS models. This archive contains everything behind the theorems, numbers, tables and figures of both texts. For the technical report, one of the five
programs (DecoTengu) was also run with only its anchor replaced by a constant, which removes every reversal. `data/dhm/README.md` also corrects
the description of the DecoTengu model in the preprint (ZHL-16B, not ZHL-16C).

- **`paper/`** — the preprint (`main.tex`, `main.pdf`) and its figures.
- **`lean/`** — the Lean 4 development (`Marsh/`, collected by `Marsh.lean`). `Audit.lean` prints the axioms of the audited
  declarations; `audit_output.txt` is its output. Every audited declaration depends only on `propext`, `Classical.choice`
  and `Quot.sound`.
- **`drivers/`** — host harnesses for hwOS, OSTC4, Subsurface and dive-deco, with patches and pinned upstream commits;
  DecoTengu is downloaded here and imported directly by scripts in `data/`. `bash drivers/build_all.sh` fetches the upstream sources and builds everything into `drivers/build/`;
  `drivers/README.md` gives a representative check and maps each firmware-based item of the preprint to its binary, input,
  script and output.
- **`data/`** — the reference planner, the probabilistic DCS models, the analysis scripts and their committed outputs.
  `data/README.md` maps the numbers of the preprint to the outputs that back them, `data/dhm/README.md` those of the
  technical report.

## Requirements

- Python 3.12 with the packages in `requirements.txt` (`pip install -r requirements.txt`).
- For `drivers/`: git and network access to GitHub and PyPI (the upstream programs are fetched at pinned commits and are
  not redistributed here), gcc and g++ (C++20), Rust/Cargo for dive-deco, and `qtbase5-dev libxml2-dev libxslt1-dev
  libgit2-dev pkg-config` for Subsurface.
- Lean 4 and Mathlib at the versions pinned in `lean/lean-toolchain` and `lean/lake-manifest.json`.

## Reproducing

- Firmware: `cd drivers && bash build_all.sh` (or a subset, e.g. `bash build_all.sh hwos ostc4`), then the scripts listed
  in `drivers/README.md`.
- Reference planner and risk: run the scripts in `data/` from their own directories (e.g. `cd data/risk && python3
  risk_all.py`); each writes its output next to it.
- Constant anchor in DecoTengu: `cd drivers && bash build_all.sh decotengu && bash ../data/dhm/decotengu/run_all.sh`
  (standard library only, about five minutes).
- Lean: `cd lean && lake exe cache get && lake build && lake env lean Audit.lean`, and compare with `audit_output.txt`.

## Scope

Results for the firmware are for the pinned commits run on a host computer; they make no claim about any released firmware
build, device or graphical program. Modelled risks are point estimates of two fitted models and are not clinical
validation.

## Related work

Fukui, H. (2026). *Do dive planners keep their own gradient factors? An audit of four open-source decompression codes with
Lean-proved endpoint theorems.* [arXiv:2612.05016](https://arxiv.org/abs/2612.05016); code and data https://doi.org/10.5281/zenodo.24740273. The OSTC4
coefficient correction used here is attributed to that work.

## Citation

See `CITATION.cff`. Please cite this archive: https://doi.org/10.5281/zenodo.25033675 (Zenodo, all versions). Version 1.1.0 is
https://doi.org/10.5281/zenodo.25745516 and version 1.0.0 is https://doi.org/10.5281/zenodo.25033676.

## Licence

Licences apply per directory and file; `NOTICE` lists third-party material. They are not alternatives.

- MIT (`LICENSE`): the author's original code — `lean/`, the scripts in `data/`, `drivers/build_all.sh`,
  `drivers/divedeco/`, `data/meta/glgrid.rs`; not `data/dhm/decotengu/dt_runs.py`.
- GPL-3.0-or-later (`drivers/hwos/LICENSE`, `drivers/ostc4/LICENSE`, `data/dhm/decotengu/LICENSE`): the hwOS and OSTC4
  harnesses and patches, which are built together with those GPL-3.0-or-later programs, and `dt_runs.py`, which adapts
  one function of DecoTengu.
- GPL-2.0-only (`drivers/subsurface/LICENSE`): the Subsurface drivers, shims and patch, which are linked with Subsurface's
  core.
- CC BY 4.0 (`LICENSE-CC-BY-4.0`): the author's original text, figures, grid inputs (`drivers/gridA_*_in.txt`) and analysis
  outputs, as listed there.
