import Marsh.P16
import Marsh.BTC0
import Marsh.BTC1
import Marsh.BTC2
import Marsh.BTC3
import Marsh.BTC4
import Marsh.BTC5
import Marsh.BTC6
import Marsh.BTC7
import Marsh.BTC8
import Marsh.BTC9
import Marsh.BTC10
import Marsh.BTC11
import Marsh.BTC12
import Marsh.BTC13
import Marsh.BTC14
import Marsh.BTC15

/-!
# Bottom-time paradox under the computed first-stop anchor (ZHL-16C, air, GF 30/70, 21 m)

The anchor is the computed first stop (the shallowest grid depth the bottom state meets with
GF_low), as in Baker's description and in grid-anchored planners. Instantaneous travel, 3 m grid,
whole-minute stops. 71 min at 21 m: first stop 9 m, stops 7/16/30 = 53 min. 72 min: first stop
12 m (0 min), stops 0/3/16/32 = 51 min. One more minute at the bottom shortens the stops by
2 min and the run time by 1 min. With a constant GF this cannot happen (`greedy_mono_init`).
-/

open Real

namespace Marsh.P16

lemma bp_f71_0 : B71 0 ≤ tol 0 9 0.3 := le_trans (Xb_B71_0).2 (by norm_num [tol, gfz, Pa, aC_0, bC_0])
lemma bp_f71_1 : B71 1 ≤ tol 1 9 0.3 := le_trans (Xb_B71_1).2 (by norm_num [tol, gfz, Pa, aC_1, bC_1])
lemma bp_f71_2 : B71 2 ≤ tol 2 9 0.3 := le_trans (Xb_B71_2).2 (by norm_num [tol, gfz, Pa, aC_2, bC_2])
lemma bp_f71_3 : B71 3 ≤ tol 3 9 0.3 := le_trans (Xb_B71_3).2 (by norm_num [tol, gfz, Pa, aC_3, bC_3])
lemma bp_f71_4 : B71 4 ≤ tol 4 9 0.3 := le_trans (Xb_B71_4).2 (by norm_num [tol, gfz, Pa, aC_4, bC_4])
lemma bp_f71_5 : B71 5 ≤ tol 5 9 0.3 := le_trans (Xb_B71_5).2 (by norm_num [tol, gfz, Pa, aC_5, bC_5])
lemma bp_f71_6 : B71 6 ≤ tol 6 9 0.3 := le_trans (Xb_B71_6).2 (by norm_num [tol, gfz, Pa, aC_6, bC_6])
lemma bp_f71_7 : B71 7 ≤ tol 7 9 0.3 := le_trans (Xb_B71_7).2 (by norm_num [tol, gfz, Pa, aC_7, bC_7])
lemma bp_f71_8 : B71 8 ≤ tol 8 9 0.3 := le_trans (Xb_B71_8).2 (by norm_num [tol, gfz, Pa, aC_8, bC_8])
lemma bp_f71_9 : B71 9 ≤ tol 9 9 0.3 := le_trans (Xb_B71_9).2 (by norm_num [tol, gfz, Pa, aC_9, bC_9])
lemma bp_f71_10 : B71 10 ≤ tol 10 9 0.3 := le_trans (Xb_B71_10).2 (by norm_num [tol, gfz, Pa, aC_10, bC_10])
lemma bp_f71_11 : B71 11 ≤ tol 11 9 0.3 := le_trans (Xb_B71_11).2 (by norm_num [tol, gfz, Pa, aC_11, bC_11])
lemma bp_f71_12 : B71 12 ≤ tol 12 9 0.3 := le_trans (Xb_B71_12).2 (by norm_num [tol, gfz, Pa, aC_12, bC_12])
lemma bp_f71_13 : B71 13 ≤ tol 13 9 0.3 := le_trans (Xb_B71_13).2 (by norm_num [tol, gfz, Pa, aC_13, bC_13])
lemma bp_f71_14 : B71 14 ≤ tol 14 9 0.3 := le_trans (Xb_B71_14).2 (by norm_num [tol, gfz, Pa, aC_14, bC_14])
lemma bp_f71_15 : B71 15 ≤ tol 15 9 0.3 := le_trans (Xb_B71_15).2 (by norm_num [tol, gfz, Pa, aC_15, bC_15])
theorem bp_f71 : ∀ i, B71 i ≤ tol i 9 0.3 := by
  intro i; fin_cases i
  exacts [bp_f71_0, bp_f71_1, bp_f71_2, bp_f71_3, bp_f71_4, bp_f71_5, bp_f71_6, bp_f71_7, bp_f71_8, bp_f71_9, bp_f71_10, bp_f71_11, bp_f71_12, bp_f71_13, bp_f71_14, bp_f71_15]
lemma bp_a9_0 : A9 0 7 ≤ tol 0 6 (gfz 9 6) := le_trans (Xb_A9_7_0).2 (by norm_num [tol, gfz, Pa, aC_0, bC_0])
lemma bp_a9_1 : A9 1 7 ≤ tol 1 6 (gfz 9 6) := le_trans (Xb_A9_7_1).2 (by norm_num [tol, gfz, Pa, aC_1, bC_1])
lemma bp_a9_2 : A9 2 7 ≤ tol 2 6 (gfz 9 6) := le_trans (Xb_A9_7_2).2 (by norm_num [tol, gfz, Pa, aC_2, bC_2])
lemma bp_a9_3 : A9 3 7 ≤ tol 3 6 (gfz 9 6) := le_trans (Xb_A9_7_3).2 (by norm_num [tol, gfz, Pa, aC_3, bC_3])
lemma bp_a9_4 : A9 4 7 ≤ tol 4 6 (gfz 9 6) := le_trans (Xb_A9_7_4).2 (by norm_num [tol, gfz, Pa, aC_4, bC_4])
lemma bp_a9_5 : A9 5 7 ≤ tol 5 6 (gfz 9 6) := le_trans (Xb_A9_7_5).2 (by norm_num [tol, gfz, Pa, aC_5, bC_5])
lemma bp_a9_6 : A9 6 7 ≤ tol 6 6 (gfz 9 6) := le_trans (Xb_A9_7_6).2 (by norm_num [tol, gfz, Pa, aC_6, bC_6])
lemma bp_a9_7 : A9 7 7 ≤ tol 7 6 (gfz 9 6) := le_trans (Xb_A9_7_7).2 (by norm_num [tol, gfz, Pa, aC_7, bC_7])
lemma bp_a9_8 : A9 8 7 ≤ tol 8 6 (gfz 9 6) := le_trans (Xb_A9_7_8).2 (by norm_num [tol, gfz, Pa, aC_8, bC_8])
lemma bp_a9_9 : A9 9 7 ≤ tol 9 6 (gfz 9 6) := le_trans (Xb_A9_7_9).2 (by norm_num [tol, gfz, Pa, aC_9, bC_9])
lemma bp_a9_10 : A9 10 7 ≤ tol 10 6 (gfz 9 6) := le_trans (Xb_A9_7_10).2 (by norm_num [tol, gfz, Pa, aC_10, bC_10])
lemma bp_a9_11 : A9 11 7 ≤ tol 11 6 (gfz 9 6) := le_trans (Xb_A9_7_11).2 (by norm_num [tol, gfz, Pa, aC_11, bC_11])
lemma bp_a9_12 : A9 12 7 ≤ tol 12 6 (gfz 9 6) := le_trans (Xb_A9_7_12).2 (by norm_num [tol, gfz, Pa, aC_12, bC_12])
lemma bp_a9_13 : A9 13 7 ≤ tol 13 6 (gfz 9 6) := le_trans (Xb_A9_7_13).2 (by norm_num [tol, gfz, Pa, aC_13, bC_13])
lemma bp_a9_14 : A9 14 7 ≤ tol 14 6 (gfz 9 6) := le_trans (Xb_A9_7_14).2 (by norm_num [tol, gfz, Pa, aC_14, bC_14])
lemma bp_a9_15 : A9 15 7 ≤ tol 15 6 (gfz 9 6) := le_trans (Xb_A9_7_15).2 (by norm_num [tol, gfz, Pa, aC_15, bC_15])
theorem bp_a9 : ∀ i, A9 i 7 ≤ tol i 6 (gfz 9 6) := by
  intro i; fin_cases i
  exacts [bp_a9_0, bp_a9_1, bp_a9_2, bp_a9_3, bp_a9_4, bp_a9_5, bp_a9_6, bp_a9_7, bp_a9_8, bp_a9_9, bp_a9_10, bp_a9_11, bp_a9_12, bp_a9_13, bp_a9_14, bp_a9_15]
lemma bp_a6_0 : A6 0 16 ≤ tol 0 3 (gfz 9 3) := le_trans (Xb_A6_16_0).2 (by norm_num [tol, gfz, Pa, aC_0, bC_0])
lemma bp_a6_1 : A6 1 16 ≤ tol 1 3 (gfz 9 3) := le_trans (Xb_A6_16_1).2 (by norm_num [tol, gfz, Pa, aC_1, bC_1])
lemma bp_a6_2 : A6 2 16 ≤ tol 2 3 (gfz 9 3) := le_trans (Xb_A6_16_2).2 (by norm_num [tol, gfz, Pa, aC_2, bC_2])
lemma bp_a6_3 : A6 3 16 ≤ tol 3 3 (gfz 9 3) := le_trans (Xb_A6_16_3).2 (by norm_num [tol, gfz, Pa, aC_3, bC_3])
lemma bp_a6_4 : A6 4 16 ≤ tol 4 3 (gfz 9 3) := le_trans (Xb_A6_16_4).2 (by norm_num [tol, gfz, Pa, aC_4, bC_4])
lemma bp_a6_5 : A6 5 16 ≤ tol 5 3 (gfz 9 3) := le_trans (Xb_A6_16_5).2 (by norm_num [tol, gfz, Pa, aC_5, bC_5])
lemma bp_a6_6 : A6 6 16 ≤ tol 6 3 (gfz 9 3) := le_trans (Xb_A6_16_6).2 (by norm_num [tol, gfz, Pa, aC_6, bC_6])
lemma bp_a6_7 : A6 7 16 ≤ tol 7 3 (gfz 9 3) := le_trans (Xb_A6_16_7).2 (by norm_num [tol, gfz, Pa, aC_7, bC_7])
lemma bp_a6_8 : A6 8 16 ≤ tol 8 3 (gfz 9 3) := le_trans (Xb_A6_16_8).2 (by norm_num [tol, gfz, Pa, aC_8, bC_8])
lemma bp_a6_9 : A6 9 16 ≤ tol 9 3 (gfz 9 3) := le_trans (Xb_A6_16_9).2 (by norm_num [tol, gfz, Pa, aC_9, bC_9])
lemma bp_a6_10 : A6 10 16 ≤ tol 10 3 (gfz 9 3) := le_trans (Xb_A6_16_10).2 (by norm_num [tol, gfz, Pa, aC_10, bC_10])
lemma bp_a6_11 : A6 11 16 ≤ tol 11 3 (gfz 9 3) := le_trans (Xb_A6_16_11).2 (by norm_num [tol, gfz, Pa, aC_11, bC_11])
lemma bp_a6_12 : A6 12 16 ≤ tol 12 3 (gfz 9 3) := le_trans (Xb_A6_16_12).2 (by norm_num [tol, gfz, Pa, aC_12, bC_12])
lemma bp_a6_13 : A6 13 16 ≤ tol 13 3 (gfz 9 3) := le_trans (Xb_A6_16_13).2 (by norm_num [tol, gfz, Pa, aC_13, bC_13])
lemma bp_a6_14 : A6 14 16 ≤ tol 14 3 (gfz 9 3) := le_trans (Xb_A6_16_14).2 (by norm_num [tol, gfz, Pa, aC_14, bC_14])
lemma bp_a6_15 : A6 15 16 ≤ tol 15 3 (gfz 9 3) := le_trans (Xb_A6_16_15).2 (by norm_num [tol, gfz, Pa, aC_15, bC_15])
theorem bp_a6 : ∀ i, A6 i 16 ≤ tol i 3 (gfz 9 3) := by
  intro i; fin_cases i
  exacts [bp_a6_0, bp_a6_1, bp_a6_2, bp_a6_3, bp_a6_4, bp_a6_5, bp_a6_6, bp_a6_7, bp_a6_8, bp_a6_9, bp_a6_10, bp_a6_11, bp_a6_12, bp_a6_13, bp_a6_14, bp_a6_15]
lemma bp_a3_0 : A3 0 30 ≤ tol 0 0 0.7 := le_trans (Xb_A3_30_0).2 (by norm_num [tol, gfz, Pa, aC_0, bC_0])
lemma bp_a3_1 : A3 1 30 ≤ tol 1 0 0.7 := le_trans (Xb_A3_30_1).2 (by norm_num [tol, gfz, Pa, aC_1, bC_1])
lemma bp_a3_2 : A3 2 30 ≤ tol 2 0 0.7 := le_trans (Xb_A3_30_2).2 (by norm_num [tol, gfz, Pa, aC_2, bC_2])
lemma bp_a3_3 : A3 3 30 ≤ tol 3 0 0.7 := le_trans (Xb_A3_30_3).2 (by norm_num [tol, gfz, Pa, aC_3, bC_3])
lemma bp_a3_4 : A3 4 30 ≤ tol 4 0 0.7 := le_trans (Xb_A3_30_4).2 (by norm_num [tol, gfz, Pa, aC_4, bC_4])
lemma bp_a3_5 : A3 5 30 ≤ tol 5 0 0.7 := le_trans (Xb_A3_30_5).2 (by norm_num [tol, gfz, Pa, aC_5, bC_5])
lemma bp_a3_6 : A3 6 30 ≤ tol 6 0 0.7 := le_trans (Xb_A3_30_6).2 (by norm_num [tol, gfz, Pa, aC_6, bC_6])
lemma bp_a3_7 : A3 7 30 ≤ tol 7 0 0.7 := le_trans (Xb_A3_30_7).2 (by norm_num [tol, gfz, Pa, aC_7, bC_7])
lemma bp_a3_8 : A3 8 30 ≤ tol 8 0 0.7 := le_trans (Xb_A3_30_8).2 (by norm_num [tol, gfz, Pa, aC_8, bC_8])
lemma bp_a3_9 : A3 9 30 ≤ tol 9 0 0.7 := le_trans (Xb_A3_30_9).2 (by norm_num [tol, gfz, Pa, aC_9, bC_9])
lemma bp_a3_10 : A3 10 30 ≤ tol 10 0 0.7 := le_trans (Xb_A3_30_10).2 (by norm_num [tol, gfz, Pa, aC_10, bC_10])
lemma bp_a3_11 : A3 11 30 ≤ tol 11 0 0.7 := le_trans (Xb_A3_30_11).2 (by norm_num [tol, gfz, Pa, aC_11, bC_11])
lemma bp_a3_12 : A3 12 30 ≤ tol 12 0 0.7 := le_trans (Xb_A3_30_12).2 (by norm_num [tol, gfz, Pa, aC_12, bC_12])
lemma bp_a3_13 : A3 13 30 ≤ tol 13 0 0.7 := le_trans (Xb_A3_30_13).2 (by norm_num [tol, gfz, Pa, aC_13, bC_13])
lemma bp_a3_14 : A3 14 30 ≤ tol 14 0 0.7 := le_trans (Xb_A3_30_14).2 (by norm_num [tol, gfz, Pa, aC_14, bC_14])
lemma bp_a3_15 : A3 15 30 ≤ tol 15 0 0.7 := le_trans (Xb_A3_30_15).2 (by norm_num [tol, gfz, Pa, aC_15, bC_15])
theorem bp_a3 : ∀ i, A3 i 30 ≤ tol i 0 0.7 := by
  intro i; fin_cases i
  exacts [bp_a3_0, bp_a3_1, bp_a3_2, bp_a3_3, bp_a3_4, bp_a3_5, bp_a3_6, bp_a3_7, bp_a3_8, bp_a3_9, bp_a3_10, bp_a3_11, bp_a3_12, bp_a3_13, bp_a3_14, bp_a3_15]
lemma bp_f72_0 : B72 0 ≤ tol 0 12 0.3 := le_trans (Xb_B72_0).2 (by norm_num [tol, gfz, Pa, aC_0, bC_0])
lemma bp_f72_1 : B72 1 ≤ tol 1 12 0.3 := le_trans (Xb_B72_1).2 (by norm_num [tol, gfz, Pa, aC_1, bC_1])
lemma bp_f72_2 : B72 2 ≤ tol 2 12 0.3 := le_trans (Xb_B72_2).2 (by norm_num [tol, gfz, Pa, aC_2, bC_2])
lemma bp_f72_3 : B72 3 ≤ tol 3 12 0.3 := le_trans (Xb_B72_3).2 (by norm_num [tol, gfz, Pa, aC_3, bC_3])
lemma bp_f72_4 : B72 4 ≤ tol 4 12 0.3 := le_trans (Xb_B72_4).2 (by norm_num [tol, gfz, Pa, aC_4, bC_4])
lemma bp_f72_5 : B72 5 ≤ tol 5 12 0.3 := le_trans (Xb_B72_5).2 (by norm_num [tol, gfz, Pa, aC_5, bC_5])
lemma bp_f72_6 : B72 6 ≤ tol 6 12 0.3 := le_trans (Xb_B72_6).2 (by norm_num [tol, gfz, Pa, aC_6, bC_6])
lemma bp_f72_7 : B72 7 ≤ tol 7 12 0.3 := le_trans (Xb_B72_7).2 (by norm_num [tol, gfz, Pa, aC_7, bC_7])
lemma bp_f72_8 : B72 8 ≤ tol 8 12 0.3 := le_trans (Xb_B72_8).2 (by norm_num [tol, gfz, Pa, aC_8, bC_8])
lemma bp_f72_9 : B72 9 ≤ tol 9 12 0.3 := le_trans (Xb_B72_9).2 (by norm_num [tol, gfz, Pa, aC_9, bC_9])
lemma bp_f72_10 : B72 10 ≤ tol 10 12 0.3 := le_trans (Xb_B72_10).2 (by norm_num [tol, gfz, Pa, aC_10, bC_10])
lemma bp_f72_11 : B72 11 ≤ tol 11 12 0.3 := le_trans (Xb_B72_11).2 (by norm_num [tol, gfz, Pa, aC_11, bC_11])
lemma bp_f72_12 : B72 12 ≤ tol 12 12 0.3 := le_trans (Xb_B72_12).2 (by norm_num [tol, gfz, Pa, aC_12, bC_12])
lemma bp_f72_13 : B72 13 ≤ tol 13 12 0.3 := le_trans (Xb_B72_13).2 (by norm_num [tol, gfz, Pa, aC_13, bC_13])
lemma bp_f72_14 : B72 14 ≤ tol 14 12 0.3 := le_trans (Xb_B72_14).2 (by norm_num [tol, gfz, Pa, aC_14, bC_14])
lemma bp_f72_15 : B72 15 ≤ tol 15 12 0.3 := le_trans (Xb_B72_15).2 (by norm_num [tol, gfz, Pa, aC_15, bC_15])
theorem bp_f72 : ∀ i, B72 i ≤ tol i 12 0.3 := by
  intro i; fin_cases i
  exacts [bp_f72_0, bp_f72_1, bp_f72_2, bp_f72_3, bp_f72_4, bp_f72_5, bp_f72_6, bp_f72_7, bp_f72_8, bp_f72_9, bp_f72_10, bp_f72_11, bp_f72_12, bp_f72_13, bp_f72_14, bp_f72_15]
lemma bp_c12_0 : B72 0 ≤ tol 0 9 (gfz 12 9) := le_trans (Xb_B72_0).2 (by norm_num [tol, gfz, Pa, aC_0, bC_0])
lemma bp_c12_1 : B72 1 ≤ tol 1 9 (gfz 12 9) := le_trans (Xb_B72_1).2 (by norm_num [tol, gfz, Pa, aC_1, bC_1])
lemma bp_c12_2 : B72 2 ≤ tol 2 9 (gfz 12 9) := le_trans (Xb_B72_2).2 (by norm_num [tol, gfz, Pa, aC_2, bC_2])
lemma bp_c12_3 : B72 3 ≤ tol 3 9 (gfz 12 9) := le_trans (Xb_B72_3).2 (by norm_num [tol, gfz, Pa, aC_3, bC_3])
lemma bp_c12_4 : B72 4 ≤ tol 4 9 (gfz 12 9) := le_trans (Xb_B72_4).2 (by norm_num [tol, gfz, Pa, aC_4, bC_4])
lemma bp_c12_5 : B72 5 ≤ tol 5 9 (gfz 12 9) := le_trans (Xb_B72_5).2 (by norm_num [tol, gfz, Pa, aC_5, bC_5])
lemma bp_c12_6 : B72 6 ≤ tol 6 9 (gfz 12 9) := le_trans (Xb_B72_6).2 (by norm_num [tol, gfz, Pa, aC_6, bC_6])
lemma bp_c12_7 : B72 7 ≤ tol 7 9 (gfz 12 9) := le_trans (Xb_B72_7).2 (by norm_num [tol, gfz, Pa, aC_7, bC_7])
lemma bp_c12_8 : B72 8 ≤ tol 8 9 (gfz 12 9) := le_trans (Xb_B72_8).2 (by norm_num [tol, gfz, Pa, aC_8, bC_8])
lemma bp_c12_9 : B72 9 ≤ tol 9 9 (gfz 12 9) := le_trans (Xb_B72_9).2 (by norm_num [tol, gfz, Pa, aC_9, bC_9])
lemma bp_c12_10 : B72 10 ≤ tol 10 9 (gfz 12 9) := le_trans (Xb_B72_10).2 (by norm_num [tol, gfz, Pa, aC_10, bC_10])
lemma bp_c12_11 : B72 11 ≤ tol 11 9 (gfz 12 9) := le_trans (Xb_B72_11).2 (by norm_num [tol, gfz, Pa, aC_11, bC_11])
lemma bp_c12_12 : B72 12 ≤ tol 12 9 (gfz 12 9) := le_trans (Xb_B72_12).2 (by norm_num [tol, gfz, Pa, aC_12, bC_12])
lemma bp_c12_13 : B72 13 ≤ tol 13 9 (gfz 12 9) := le_trans (Xb_B72_13).2 (by norm_num [tol, gfz, Pa, aC_13, bC_13])
lemma bp_c12_14 : B72 14 ≤ tol 14 9 (gfz 12 9) := le_trans (Xb_B72_14).2 (by norm_num [tol, gfz, Pa, aC_14, bC_14])
lemma bp_c12_15 : B72 15 ≤ tol 15 9 (gfz 12 9) := le_trans (Xb_B72_15).2 (by norm_num [tol, gfz, Pa, aC_15, bC_15])
theorem bp_c12 : ∀ i, B72 i ≤ tol i 9 (gfz 12 9) := by
  intro i; fin_cases i
  exacts [bp_c12_0, bp_c12_1, bp_c12_2, bp_c12_3, bp_c12_4, bp_c12_5, bp_c12_6, bp_c12_7, bp_c12_8, bp_c12_9, bp_c12_10, bp_c12_11, bp_c12_12, bp_c12_13, bp_c12_14, bp_c12_15]
lemma bp_c9_0 : C9 0 3 ≤ tol 0 6 (gfz 12 6) := le_trans (Xb_C9_3_0).2 (by norm_num [tol, gfz, Pa, aC_0, bC_0])
lemma bp_c9_1 : C9 1 3 ≤ tol 1 6 (gfz 12 6) := le_trans (Xb_C9_3_1).2 (by norm_num [tol, gfz, Pa, aC_1, bC_1])
lemma bp_c9_2 : C9 2 3 ≤ tol 2 6 (gfz 12 6) := le_trans (Xb_C9_3_2).2 (by norm_num [tol, gfz, Pa, aC_2, bC_2])
lemma bp_c9_3 : C9 3 3 ≤ tol 3 6 (gfz 12 6) := le_trans (Xb_C9_3_3).2 (by norm_num [tol, gfz, Pa, aC_3, bC_3])
lemma bp_c9_4 : C9 4 3 ≤ tol 4 6 (gfz 12 6) := le_trans (Xb_C9_3_4).2 (by norm_num [tol, gfz, Pa, aC_4, bC_4])
lemma bp_c9_5 : C9 5 3 ≤ tol 5 6 (gfz 12 6) := le_trans (Xb_C9_3_5).2 (by norm_num [tol, gfz, Pa, aC_5, bC_5])
lemma bp_c9_6 : C9 6 3 ≤ tol 6 6 (gfz 12 6) := le_trans (Xb_C9_3_6).2 (by norm_num [tol, gfz, Pa, aC_6, bC_6])
lemma bp_c9_7 : C9 7 3 ≤ tol 7 6 (gfz 12 6) := le_trans (Xb_C9_3_7).2 (by norm_num [tol, gfz, Pa, aC_7, bC_7])
lemma bp_c9_8 : C9 8 3 ≤ tol 8 6 (gfz 12 6) := le_trans (Xb_C9_3_8).2 (by norm_num [tol, gfz, Pa, aC_8, bC_8])
lemma bp_c9_9 : C9 9 3 ≤ tol 9 6 (gfz 12 6) := le_trans (Xb_C9_3_9).2 (by norm_num [tol, gfz, Pa, aC_9, bC_9])
lemma bp_c9_10 : C9 10 3 ≤ tol 10 6 (gfz 12 6) := le_trans (Xb_C9_3_10).2 (by norm_num [tol, gfz, Pa, aC_10, bC_10])
lemma bp_c9_11 : C9 11 3 ≤ tol 11 6 (gfz 12 6) := le_trans (Xb_C9_3_11).2 (by norm_num [tol, gfz, Pa, aC_11, bC_11])
lemma bp_c9_12 : C9 12 3 ≤ tol 12 6 (gfz 12 6) := le_trans (Xb_C9_3_12).2 (by norm_num [tol, gfz, Pa, aC_12, bC_12])
lemma bp_c9_13 : C9 13 3 ≤ tol 13 6 (gfz 12 6) := le_trans (Xb_C9_3_13).2 (by norm_num [tol, gfz, Pa, aC_13, bC_13])
lemma bp_c9_14 : C9 14 3 ≤ tol 14 6 (gfz 12 6) := le_trans (Xb_C9_3_14).2 (by norm_num [tol, gfz, Pa, aC_14, bC_14])
lemma bp_c9_15 : C9 15 3 ≤ tol 15 6 (gfz 12 6) := le_trans (Xb_C9_3_15).2 (by norm_num [tol, gfz, Pa, aC_15, bC_15])
theorem bp_c9 : ∀ i, C9 i 3 ≤ tol i 6 (gfz 12 6) := by
  intro i; fin_cases i
  exacts [bp_c9_0, bp_c9_1, bp_c9_2, bp_c9_3, bp_c9_4, bp_c9_5, bp_c9_6, bp_c9_7, bp_c9_8, bp_c9_9, bp_c9_10, bp_c9_11, bp_c9_12, bp_c9_13, bp_c9_14, bp_c9_15]
lemma bp_c6_0 : C6 0 16 ≤ tol 0 3 (gfz 12 3) := le_trans (Xb_C6_16_0).2 (by norm_num [tol, gfz, Pa, aC_0, bC_0])
lemma bp_c6_1 : C6 1 16 ≤ tol 1 3 (gfz 12 3) := le_trans (Xb_C6_16_1).2 (by norm_num [tol, gfz, Pa, aC_1, bC_1])
lemma bp_c6_2 : C6 2 16 ≤ tol 2 3 (gfz 12 3) := le_trans (Xb_C6_16_2).2 (by norm_num [tol, gfz, Pa, aC_2, bC_2])
lemma bp_c6_3 : C6 3 16 ≤ tol 3 3 (gfz 12 3) := le_trans (Xb_C6_16_3).2 (by norm_num [tol, gfz, Pa, aC_3, bC_3])
lemma bp_c6_4 : C6 4 16 ≤ tol 4 3 (gfz 12 3) := le_trans (Xb_C6_16_4).2 (by norm_num [tol, gfz, Pa, aC_4, bC_4])
lemma bp_c6_5 : C6 5 16 ≤ tol 5 3 (gfz 12 3) := le_trans (Xb_C6_16_5).2 (by norm_num [tol, gfz, Pa, aC_5, bC_5])
lemma bp_c6_6 : C6 6 16 ≤ tol 6 3 (gfz 12 3) := le_trans (Xb_C6_16_6).2 (by norm_num [tol, gfz, Pa, aC_6, bC_6])
lemma bp_c6_7 : C6 7 16 ≤ tol 7 3 (gfz 12 3) := le_trans (Xb_C6_16_7).2 (by norm_num [tol, gfz, Pa, aC_7, bC_7])
lemma bp_c6_8 : C6 8 16 ≤ tol 8 3 (gfz 12 3) := le_trans (Xb_C6_16_8).2 (by norm_num [tol, gfz, Pa, aC_8, bC_8])
lemma bp_c6_9 : C6 9 16 ≤ tol 9 3 (gfz 12 3) := le_trans (Xb_C6_16_9).2 (by norm_num [tol, gfz, Pa, aC_9, bC_9])
lemma bp_c6_10 : C6 10 16 ≤ tol 10 3 (gfz 12 3) := le_trans (Xb_C6_16_10).2 (by norm_num [tol, gfz, Pa, aC_10, bC_10])
lemma bp_c6_11 : C6 11 16 ≤ tol 11 3 (gfz 12 3) := le_trans (Xb_C6_16_11).2 (by norm_num [tol, gfz, Pa, aC_11, bC_11])
lemma bp_c6_12 : C6 12 16 ≤ tol 12 3 (gfz 12 3) := le_trans (Xb_C6_16_12).2 (by norm_num [tol, gfz, Pa, aC_12, bC_12])
lemma bp_c6_13 : C6 13 16 ≤ tol 13 3 (gfz 12 3) := le_trans (Xb_C6_16_13).2 (by norm_num [tol, gfz, Pa, aC_13, bC_13])
lemma bp_c6_14 : C6 14 16 ≤ tol 14 3 (gfz 12 3) := le_trans (Xb_C6_16_14).2 (by norm_num [tol, gfz, Pa, aC_14, bC_14])
lemma bp_c6_15 : C6 15 16 ≤ tol 15 3 (gfz 12 3) := le_trans (Xb_C6_16_15).2 (by norm_num [tol, gfz, Pa, aC_15, bC_15])
theorem bp_c6 : ∀ i, C6 i 16 ≤ tol i 3 (gfz 12 3) := by
  intro i; fin_cases i
  exacts [bp_c6_0, bp_c6_1, bp_c6_2, bp_c6_3, bp_c6_4, bp_c6_5, bp_c6_6, bp_c6_7, bp_c6_8, bp_c6_9, bp_c6_10, bp_c6_11, bp_c6_12, bp_c6_13, bp_c6_14, bp_c6_15]
lemma bp_c3_0 : C3 0 32 ≤ tol 0 0 0.7 := le_trans (Xb_C3_32_0).2 (by norm_num [tol, gfz, Pa, aC_0, bC_0])
lemma bp_c3_1 : C3 1 32 ≤ tol 1 0 0.7 := le_trans (Xb_C3_32_1).2 (by norm_num [tol, gfz, Pa, aC_1, bC_1])
lemma bp_c3_2 : C3 2 32 ≤ tol 2 0 0.7 := le_trans (Xb_C3_32_2).2 (by norm_num [tol, gfz, Pa, aC_2, bC_2])
lemma bp_c3_3 : C3 3 32 ≤ tol 3 0 0.7 := le_trans (Xb_C3_32_3).2 (by norm_num [tol, gfz, Pa, aC_3, bC_3])
lemma bp_c3_4 : C3 4 32 ≤ tol 4 0 0.7 := le_trans (Xb_C3_32_4).2 (by norm_num [tol, gfz, Pa, aC_4, bC_4])
lemma bp_c3_5 : C3 5 32 ≤ tol 5 0 0.7 := le_trans (Xb_C3_32_5).2 (by norm_num [tol, gfz, Pa, aC_5, bC_5])
lemma bp_c3_6 : C3 6 32 ≤ tol 6 0 0.7 := le_trans (Xb_C3_32_6).2 (by norm_num [tol, gfz, Pa, aC_6, bC_6])
lemma bp_c3_7 : C3 7 32 ≤ tol 7 0 0.7 := le_trans (Xb_C3_32_7).2 (by norm_num [tol, gfz, Pa, aC_7, bC_7])
lemma bp_c3_8 : C3 8 32 ≤ tol 8 0 0.7 := le_trans (Xb_C3_32_8).2 (by norm_num [tol, gfz, Pa, aC_8, bC_8])
lemma bp_c3_9 : C3 9 32 ≤ tol 9 0 0.7 := le_trans (Xb_C3_32_9).2 (by norm_num [tol, gfz, Pa, aC_9, bC_9])
lemma bp_c3_10 : C3 10 32 ≤ tol 10 0 0.7 := le_trans (Xb_C3_32_10).2 (by norm_num [tol, gfz, Pa, aC_10, bC_10])
lemma bp_c3_11 : C3 11 32 ≤ tol 11 0 0.7 := le_trans (Xb_C3_32_11).2 (by norm_num [tol, gfz, Pa, aC_11, bC_11])
lemma bp_c3_12 : C3 12 32 ≤ tol 12 0 0.7 := le_trans (Xb_C3_32_12).2 (by norm_num [tol, gfz, Pa, aC_12, bC_12])
lemma bp_c3_13 : C3 13 32 ≤ tol 13 0 0.7 := le_trans (Xb_C3_32_13).2 (by norm_num [tol, gfz, Pa, aC_13, bC_13])
lemma bp_c3_14 : C3 14 32 ≤ tol 14 0 0.7 := le_trans (Xb_C3_32_14).2 (by norm_num [tol, gfz, Pa, aC_14, bC_14])
lemma bp_c3_15 : C3 15 32 ≤ tol 15 0 0.7 := le_trans (Xb_C3_32_15).2 (by norm_num [tol, gfz, Pa, aC_15, bC_15])
theorem bp_c3 : ∀ i, C3 i 32 ≤ tol i 0 0.7 := by
  intro i; fin_cases i
  exacts [bp_c3_0, bp_c3_1, bp_c3_2, bp_c3_3, bp_c3_4, bp_c3_5, bp_c3_6, bp_c3_7, bp_c3_8, bp_c3_9, bp_c3_10, bp_c3_11, bp_c3_12, bp_c3_13, bp_c3_14, bp_c3_15]
lemma bf_f71 : tol 2 6 0.3 < B71 2 := lt_of_lt_of_le (by norm_num [tol, gfz, Pa, aC_2, bC_2]) (Xb_B71_2).1
lemma bf_a9 : tol 4 6 (gfz 9 6) < A9 4 6 := lt_of_lt_of_le (by norm_num [tol, gfz, Pa, aC_4, bC_4]) (Xb_A9_6_4).1
lemma be_a9 : q 9 ≤ B71 4 := le_trans (by norm_num [q, Pa]) (Xb_B71_4).1
lemma bf_a6 : tol 5 3 (gfz 9 3) < A6 5 15 := lt_of_lt_of_le (by norm_num [tol, gfz, Pa, aC_5, bC_5]) (Xb_A6_15_5).1
lemma be_a6 : q 6 ≤ A9 5 7 := le_trans (by norm_num [q, Pa]) (Xb_A9_7_5).1
lemma bf_a3 : tol 6 0 0.7 < A3 6 29 := lt_of_lt_of_le (by norm_num [tol, gfz, Pa, aC_6, bC_6]) (Xb_A3_29_6).1
lemma be_a3 : q 3 ≤ A6 6 16 := le_trans (by norm_num [q, Pa]) (Xb_A6_16_6).1
lemma bf_f72 : tol 3 9 0.3 < B72 3 := lt_of_lt_of_le (by norm_num [tol, gfz, Pa, aC_3, bC_3]) (Xb_B72_3).1
lemma bf_c9 : tol 3 6 (gfz 12 6) < C9 3 2 := lt_of_lt_of_le (by norm_num [tol, gfz, Pa, aC_3, bC_3]) (Xb_C9_2_3).1
lemma be_c9 : q 9 ≤ B72 3 := le_trans (by norm_num [q, Pa]) (Xb_B72_3).1
lemma bf_c6 : tol 5 3 (gfz 12 3) < C6 5 15 := lt_of_lt_of_le (by norm_num [tol, gfz, Pa, aC_5, bC_5]) (Xb_C6_15_5).1
lemma be_c6 : q 6 ≤ C9 5 3 := le_trans (by norm_num [q, Pa]) (Xb_C9_3_5).1
lemma bf_c3 : tol 6 0 0.7 < C3 6 31 := lt_of_lt_of_le (by norm_num [tol, gfz, Pa, aC_6, bC_6]) (Xb_C3_31_6).1
lemma be_c3 : q 3 ≤ C6 6 16 := le_trans (by norm_num [q, Pa]) (Xb_C6_16_6).1

/-- 71 min at the bottom: computed first stop 9 m, stops 7 / 16 / 30 min. -/
def Plan71 : Prop :=
  (∀ i, B71 i ≤ tol i 9 0.3) ∧ (∃ i, tol i 6 0.3 < B71 i) ∧
    Greedy (fun t i => A9 i t) 6 (gfz 9 6) 7 ∧ Greedy (fun t i => A6 i t) 3 (gfz 9 3) 16 ∧
    Greedy (fun t i => A3 i t) 0 0.7 30

/-- 72 min at the bottom: computed first stop 12 m (0 min), stops 0 / 3 / 16 / 32 min. -/
def Plan72 : Prop :=
  (∀ i, B72 i ≤ tol i 12 0.3) ∧ (∃ i, tol i 9 0.3 < B72 i) ∧ (∀ i, B72 i ≤ tol i 9 (gfz 12 9)) ∧
    Greedy (fun t i => C9 i t) 6 (gfz 12 6) 3 ∧ Greedy (fun t i => C6 i t) 3 (gfz 12 3) 16 ∧
    Greedy (fun t i => C3 i t) 0 0.7 32

theorem plan71 : Plan71 :=
  ⟨bp_f71, ⟨_, bf_f71⟩,
   greedy_of (fun _ _ => rfl) bp_a9 _ be_a9 6 (by norm_num) bf_a9,
   greedy_of (fun _ _ => rfl) bp_a6 _ be_a6 15 (by norm_num) bf_a6,
   greedy_of (fun _ _ => rfl) bp_a3 _ be_a3 29 (by norm_num) bf_a3⟩

theorem plan72 : Plan72 :=
  ⟨bp_f72, ⟨_, bf_f72⟩, bp_c12,
   greedy_of (fun _ _ => rfl) bp_c9 _ be_c9 2 (by norm_num) bf_c9,
   greedy_of (fun _ _ => rfl) bp_c6 _ be_c6 15 (by norm_num) bf_c6,
   greedy_of (fun _ _ => rfl) bp_c3 _ be_c3 31 (by norm_num) bf_c3⟩

/-- **Bottom-time paradox.** One more minute at the bottom: 2 min less of stops, 1 min less of run
time (instantaneous travel). -/
theorem bottom_time_paradox :
    Plan71 ∧ Plan72 ∧ (0 + 3 + 16 + 32 : ℕ) < 7 + 16 + 30 ∧ (72 + 51 : ℕ) < 71 + 53 :=
  ⟨plan71, plan72, by norm_num, by norm_num⟩

end Marsh.P16

