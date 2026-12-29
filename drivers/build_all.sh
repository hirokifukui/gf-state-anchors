#!/usr/bin/env bash
# Build all firmware harnesses from pinned upstream commits. Run from this directory: bash build_all.sh [hwos|ostc4|subsurface|divedeco|decotengu ...]
# Requires: git, gcc, g++ (C++20), pkg-config with Qt5Core/Qt5Gui, libxml2, libxslt, libgit2 headers (Subsurface), cargo (dive-deco), python3/pip (DecoTengu).
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); cd "$HERE"; mkdir -p up build
fetch() { # fetch <dir> <url> <full sha>
  [ -d "$1/.git" ] || { git init -q "$1"; git -C "$1" remote add origin "$2"; }
  git -C "$1" fetch -q --depth 1 origin "$3"; git -C "$1" checkout -q --force FETCH_HEAD; }
want() { [ $# -eq 0 ] && return 0; for w in "${TARGETS[@]}"; do [ "$w" = "$1" ] && return 0; done; return 1; }
TARGETS=("$@")
if [ ${#TARGETS[@]} -eq 0 ] || want hwos; then
  fetch up/hw https://github.com/mikeller/hwos_code 794b0dcdad4779a13b51d0c1d19f72e5320747e7
  mkdir -p build/hwos; cp up/hw/src/p2_deco.c build/hwos/p2_deco_host.c; patch -s build/hwos/p2_deco_host.c hwos/p2_deco_host.diff
  gcc -O2 -DUNIX -w -Wno-parentheses -Iup/hw/src -Ibuild/hwos hwos/hw_prof.c -o build/hwos/hw_prof -lm      # profiles (grid A/B, multilevel)
  gcc -O2 -DUNIX -w -Wno-parentheses -Iup/hw/src -Ibuild/hwos hwos/hw_tc.c   -o build/hwos/hw_tc   -lm      # time consistency
  echo "hwOS: build/hwos/{hw_prof,hw_tc}"
fi
if [ ${#TARGETS[@]} -eq 0 ] || want ostc4; then
  fetch up/o4 https://github.com/mikeller/ostc4 28d8ed24c01237fbcbafd3b647a626f53c868211
  git -C up/o4 apply "$HERE/ostc4/ostc4_D3_coefficients.patch"
  mkdir -p build/ostc4; I="-Iup/o4/Discovery/Inc -Iup/o4/Common/Inc -Iostc4/stub_headers"; S="up/o4/Discovery/Src/buehlmann.c up/o4/Common/Src/decom.c ostc4/stub.c"
  gcc -O2 -w $I ostc4/o4_prof.c  $S -o build/ostc4/o4_prof -lm   # profiles (grid B, multilevel)
  gcc -O2 -w $I ostc4/harness.c  $S -o build/ostc4/harness -lm   # grid A stop tables (data/meta/ostc4d3_*.txt)
  gcc -O2 -w $I ostc4/tc.c       $S -o build/ostc4/tc      -lm   # time consistency
  echo "OSTC4: build/ostc4/{o4_prof,harness,tc}"
fi
if [ ${#TARGETS[@]} -eq 0 ] || want subsurface; then
  fetch up/ss https://github.com/subsurface/subsurface 22804ae12bb0789043c19654757fac32bee16cd0
  fetch up/libdc https://github.com/Subsurface/libdc dbf9fc7e512dbba981a613bd277c12b40ad4ae48
  B=build/subsurface; mkdir -p $B/obj $B/shim/libdivecomputer
  sed -e 's/@DC_VERSION@/0.9.0-shim/; s/@DC_VERSION_MAJOR@/0/; s/@DC_VERSION_MINOR@/9/; s/@DC_VERSION_MICRO@/0/' \
      up/libdc/include/libdivecomputer/version.h.in > $B/shim/libdivecomputer/version.h
  CXXFLAGS="-std=c++20 -O2 -fPIC $(pkg-config --cflags Qt5Core Qt5Gui libxml-2.0 libxslt libgit2)"
  INC="-I$B/shim -Iup/libdc/include -Iup/ss/core -Iup/ss"
  CORE="deco planner dive divecomputer gas gas-model event sample pref units divelist divelog equipment errorhelper subsurface-string eventtype plannernotes trip triptable divesite taxonomy tag membuffer string-format time device sha1 format po2 gettextfromc filterconstraint fulltext"
  OBJS=""; for f in $CORE; do g++ $CXXFLAGS $INC -c up/ss/core/$f.cpp -o $B/obj/$f.o; OBJS="$OBJS $B/obj/$f.o"; done
  g++ $CXXFLAGS $INC -c subsurface/shims.cpp -o $B/obj/shims.o
  g++ $CXXFLAGS $INC -c subsurface/driver.cpp -o $B/obj/driver.o
  g++ $CXXFLAGS $INC -c subsurface/driver_ml.cpp -o $B/obj/driver_ml.o
  LIBS="$(pkg-config --libs Qt5Core Qt5Gui)"
  g++ -o $B/ss_drv $B/obj/driver.o $B/obj/shims.o $OBJS $LIBS          # grid A stop tables (data/meta/subsurface_*.txt)
  g++ -o $B/ss_ml  $B/obj/driver_ml.o $B/obj/shims.o $OBJS $LIBS       # profiles (grid B, multilevel, ablation)
  # anchor-floor ablation (Section 4): same objects with the one-constant change in deco.cpp
  cp up/ss/core/deco.cpp $B/obj/deco_nofloor.cpp; (cd $B/obj && patch -s deco_nofloor.cpp "$HERE/subsurface/nofloor.diff")
  g++ $CXXFLAGS $INC -c $B/obj/deco_nofloor.cpp -o $B/obj/deco_nofloor.o
  g++ -o $B/ss_ml_nofloor $B/obj/driver_ml.o $B/obj/shims.o $(echo $OBJS | sed "s#$B/obj/deco.o#$B/obj/deco_nofloor.o#") $LIBS
  echo "Subsurface: $B/{ss_drv,ss_ml,ss_ml_nofloor}"
fi
if [ ${#TARGETS[@]} -eq 0 ] || want divedeco; then
  fetch up/dive-deco https://github.com/KG32/dive-deco 7f70ce0feba1b907c8baa18d7f3227c5e57050fe
  cp divedeco/gridpairs.rs divedeco/gridruns.rs up/dive-deco/examples/
  (cd up/dive-deco && cargo run --release --example gridpairs) | tee build/divedeco_gridA.out
  for g in bt gl b; do (cd up/dive-deco && cargo run -q --release --example gridruns -- $g) > build/dd_$g.txt; done   # data/dhm/divedeco/
fi
if [ ${#TARGETS[@]} -eq 0 ] || want decotengu; then
  mkdir -p build/decotengu; (cd build/decotengu && python3 -m pip download -q decotengu==0.14.1 --no-binary :all: --no-deps && tar xzf decotengu-0.14.1.tar.gz)
  echo "DecoTengu: build/decotengu/decotengu-0.14.1"
fi
