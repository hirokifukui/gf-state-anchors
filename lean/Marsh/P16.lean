import Marsh.P16C0
import Marsh.P16C1
import Marsh.P16C2
import Marsh.P16C3
import Marsh.P16C4
import Marsh.P16C5
import Marsh.P16C6
import Marsh.P16C7
import Marsh.P16C8
import Marsh.P16C9
import Marsh.P16C10
import Marsh.P16C11
import Marsh.P16C12
import Marsh.P16C13
import Marsh.P16C14
import Marsh.P16C15

open Real

namespace Marsh.P16

/-! ### Planner semantics -/

/-- A whole-minute stop of length `d` chosen by the planner: after `d` minutes every compartment
is below the ceiling of the next depth, and after any shorter whole-minute stop some is not. -/
structure Greedy (X : ℝ → Fin 16 → ℝ) (z g : ℝ) (d : ℕ) : Prop where
  pass : ∀ i, X d i ≤ tol i z g
  fail : ∀ j : ℕ, j < d → ∃ i, tol i z g < X j i

lemma ht_pos (i : Fin 16) : 0 < ht i := by fin_cases i <;> norm_num [ht]
lemma kk_pos (i : Fin 16) : 0 < kk i := div_pos (log_pos one_lt_two) (ht_pos i)

lemma flow_anti_t {k qz x t t' : ℝ} (hk : 0 ≤ k) (hq : qz ≤ x) (htt : t ≤ t') :
    flow k qz t' x ≤ flow k qz t x := by
  unfold flow
  have : exp (-(k * t')) ≤ exp (-(k * t)) := exp_le_exp.mpr (by nlinarith)
  nlinarith

lemma greedy_of {X : ℝ → Fin 16 → ℝ} {Y : Fin 16 → ℝ} {qz z g : ℝ} {d : ℕ}
    (hX : ∀ t i, X t i = flow (kk i) qz t (Y i))
    (hpass : ∀ i, X d i ≤ tol i z g) (i0 : Fin 16) (hq : qz ≤ Y i0) (t0 : ℝ)
    (ht0 : t0 = (d : ℝ) - 1) (hfail : tol i0 z g < X t0 i0) : Greedy X z g d := by
  refine ⟨hpass, fun j hj => ⟨i0, ?_⟩⟩
  have hj' : (j : ℝ) ≤ t0 := by
    rw [ht0]; have : (j : ℝ) + 1 ≤ d := by exact_mod_cast hj
    linarith
  rw [hX] at hfail ⊢
  exact hfail.trans_le (flow_anti_t (kk_pos i0).le hq hj')

/-- Staying at a stop never violates that stop's own ceiling (instantaneous travel). -/
lemma hold_ok {Y : Fin 16 → ℝ} {z g t : ℝ} (ht : 0 ≤ t) (hY : ∀ i, Y i ≤ tol i z g)
    (hq : ∀ i, q z ≤ tol i z g) : ∀ i, flow (kk i) (q z) t (Y i) ≤ tol i z g := by
  intro i
  unfold flow
  have h1 : exp (-(kk i * t)) ≤ 1 := by
    rw [exp_le_one_iff]; nlinarith [(kk_pos i).le]
  have h0 := exp_pos (-(kk i * t))
  have := hY i; have := hq i
  nlinarith

lemma aC_nonneg (i : Fin 16) : 0 ≤ aC i := by fin_cases i <;> norm_num [aC]
lemma bC_pos (i : Fin 16) : 0 < bC i := by fin_cases i <;> norm_num [bC]
lemma bC_le_one (i : Fin 16) : bC i ≤ 1 := by fin_cases i <;> norm_num [bC]

/-- The inspired pressure never exceeds a GF ceiling with `g ≥ 0` at the same depth. -/
lemma q_le_tol (i : Fin 16) {z g : ℝ} (hz : 0 ≤ z) (hg : 0 ≤ g) : q z ≤ tol i z g := by
  unfold q tol Pa
  have hb := bC_pos i; have hb1 := bC_le_one i; have ha := aC_nonneg i
  have hP : 0 < 1 + z / 10 := by positivity
  have : (1 + z / 10) ≤ (1 + z / 10) / bC i := by
    rw [le_div_iff₀ hb]; nlinarith
  nlinarith [mul_nonneg hg (by linarith : 0 ≤ aC i + (1 + z / 10) / bC i - (1 + z / 10))]

/-! ### Generated checks -/

lemma aC_0 : aC 0 = 1.1696 := by simp [aC]
lemma bC_0 : bC 0 = 0.5578 := by simp [bC]
lemma aC_1 : aC 1 = 1.0 := by simp [aC]
lemma bC_1 : bC 1 = 0.6514 := by simp [bC]
lemma aC_2 : aC 2 = 0.8618 := by simp [aC]
lemma bC_2 : bC 2 = 0.7222 := by simp [bC]
lemma aC_3 : aC 3 = 0.7562 := by simp [aC]
lemma bC_3 : bC 3 = 0.7825 := by simp [bC]
lemma aC_4 : aC 4 = 0.62 := by simp [aC]
lemma bC_4 : bC 4 = 0.8126 := by simp [bC]
lemma aC_5 : aC 5 = 0.5043 := by simp [aC]
lemma bC_5 : bC 5 = 0.8434 := by simp [bC]
lemma aC_6 : aC 6 = 0.441 := by simp [aC]
lemma bC_6 : bC 6 = 0.8693 := by simp [bC]
lemma aC_7 : aC 7 = 0.4 := by simp [aC]
lemma bC_7 : bC 7 = 0.891 := by simp [bC]
lemma aC_8 : aC 8 = 0.375 := by simp [aC]
lemma bC_8 : bC 8 = 0.9092 := by simp [bC]
lemma aC_9 : aC 9 = 0.35 := by simp [aC]
lemma bC_9 : bC 9 = 0.9222 := by simp [bC]
lemma aC_10 : aC 10 = 0.3295 := by simp [aC]
lemma bC_10 : bC 10 = 0.9319 := by simp [bC]
lemma aC_11 : aC 11 = 0.3065 := by simp [aC]
lemma bC_11 : bC 11 = 0.9403 := by simp [bC]
lemma aC_12 : aC 12 = 0.2835 := by simp [aC]
lemma bC_12 : bC 12 = 0.9477 := by simp [bC]
lemma aC_13 : aC 13 = 0.261 := by simp [aC]
lemma bC_13 : bC 13 = 0.9544 := by simp [bC]
lemma aC_14 : aC 14 = 0.248 := by simp [aC]
lemma bC_14 : bC 14 = 0.9602 := by simp [bC]
lemma aC_15 : aC 15 = 0.2327 := by simp [aC]
lemma bC_15 : bC 15 = 0.9653 := by simp [bC]
lemma pass_first9_0 : Pb 0 ≤ tol 0 9 0.3 := le_trans (X_Pb_0).2 (by norm_num [tol, gfz, Pa, aC_0, bC_0])
lemma pass_first9_1 : Pb 1 ≤ tol 1 9 0.3 := le_trans (X_Pb_1).2 (by norm_num [tol, gfz, Pa, aC_1, bC_1])
lemma pass_first9_2 : Pb 2 ≤ tol 2 9 0.3 := le_trans (X_Pb_2).2 (by norm_num [tol, gfz, Pa, aC_2, bC_2])
lemma pass_first9_3 : Pb 3 ≤ tol 3 9 0.3 := le_trans (X_Pb_3).2 (by norm_num [tol, gfz, Pa, aC_3, bC_3])
lemma pass_first9_4 : Pb 4 ≤ tol 4 9 0.3 := le_trans (X_Pb_4).2 (by norm_num [tol, gfz, Pa, aC_4, bC_4])
lemma pass_first9_5 : Pb 5 ≤ tol 5 9 0.3 := le_trans (X_Pb_5).2 (by norm_num [tol, gfz, Pa, aC_5, bC_5])
lemma pass_first9_6 : Pb 6 ≤ tol 6 9 0.3 := le_trans (X_Pb_6).2 (by norm_num [tol, gfz, Pa, aC_6, bC_6])
lemma pass_first9_7 : Pb 7 ≤ tol 7 9 0.3 := le_trans (X_Pb_7).2 (by norm_num [tol, gfz, Pa, aC_7, bC_7])
lemma pass_first9_8 : Pb 8 ≤ tol 8 9 0.3 := le_trans (X_Pb_8).2 (by norm_num [tol, gfz, Pa, aC_8, bC_8])
lemma pass_first9_9 : Pb 9 ≤ tol 9 9 0.3 := le_trans (X_Pb_9).2 (by norm_num [tol, gfz, Pa, aC_9, bC_9])
lemma pass_first9_10 : Pb 10 ≤ tol 10 9 0.3 := le_trans (X_Pb_10).2 (by norm_num [tol, gfz, Pa, aC_10, bC_10])
lemma pass_first9_11 : Pb 11 ≤ tol 11 9 0.3 := le_trans (X_Pb_11).2 (by norm_num [tol, gfz, Pa, aC_11, bC_11])
lemma pass_first9_12 : Pb 12 ≤ tol 12 9 0.3 := le_trans (X_Pb_12).2 (by norm_num [tol, gfz, Pa, aC_12, bC_12])
lemma pass_first9_13 : Pb 13 ≤ tol 13 9 0.3 := le_trans (X_Pb_13).2 (by norm_num [tol, gfz, Pa, aC_13, bC_13])
lemma pass_first9_14 : Pb 14 ≤ tol 14 9 0.3 := le_trans (X_Pb_14).2 (by norm_num [tol, gfz, Pa, aC_14, bC_14])
lemma pass_first9_15 : Pb 15 ≤ tol 15 9 0.3 := le_trans (X_Pb_15).2 (by norm_num [tol, gfz, Pa, aC_15, bC_15])
theorem pass_first9 : ∀ i, Pb i ≤ tol i 9 0.3 := by
  intro i; fin_cases i
  exacts [pass_first9_0, pass_first9_1, pass_first9_2, pass_first9_3, pass_first9_4, pass_first9_5, pass_first9_6, pass_first9_7, pass_first9_8, pass_first9_9, pass_first9_10, pass_first9_11, pass_first9_12, pass_first9_13, pass_first9_14, pass_first9_15]
lemma pass_s9_0 : S9 0 4 ≤ tol 0 6 (gfz 9 6) := le_trans (X_S9_4_0).2 (by norm_num [tol, gfz, Pa, aC_0, bC_0])
lemma pass_s9_1 : S9 1 4 ≤ tol 1 6 (gfz 9 6) := le_trans (X_S9_4_1).2 (by norm_num [tol, gfz, Pa, aC_1, bC_1])
lemma pass_s9_2 : S9 2 4 ≤ tol 2 6 (gfz 9 6) := le_trans (X_S9_4_2).2 (by norm_num [tol, gfz, Pa, aC_2, bC_2])
lemma pass_s9_3 : S9 3 4 ≤ tol 3 6 (gfz 9 6) := le_trans (X_S9_4_3).2 (by norm_num [tol, gfz, Pa, aC_3, bC_3])
lemma pass_s9_4 : S9 4 4 ≤ tol 4 6 (gfz 9 6) := le_trans (X_S9_4_4).2 (by norm_num [tol, gfz, Pa, aC_4, bC_4])
lemma pass_s9_5 : S9 5 4 ≤ tol 5 6 (gfz 9 6) := le_trans (X_S9_4_5).2 (by norm_num [tol, gfz, Pa, aC_5, bC_5])
lemma pass_s9_6 : S9 6 4 ≤ tol 6 6 (gfz 9 6) := le_trans (X_S9_4_6).2 (by norm_num [tol, gfz, Pa, aC_6, bC_6])
lemma pass_s9_7 : S9 7 4 ≤ tol 7 6 (gfz 9 6) := le_trans (X_S9_4_7).2 (by norm_num [tol, gfz, Pa, aC_7, bC_7])
lemma pass_s9_8 : S9 8 4 ≤ tol 8 6 (gfz 9 6) := le_trans (X_S9_4_8).2 (by norm_num [tol, gfz, Pa, aC_8, bC_8])
lemma pass_s9_9 : S9 9 4 ≤ tol 9 6 (gfz 9 6) := le_trans (X_S9_4_9).2 (by norm_num [tol, gfz, Pa, aC_9, bC_9])
lemma pass_s9_10 : S9 10 4 ≤ tol 10 6 (gfz 9 6) := le_trans (X_S9_4_10).2 (by norm_num [tol, gfz, Pa, aC_10, bC_10])
lemma pass_s9_11 : S9 11 4 ≤ tol 11 6 (gfz 9 6) := le_trans (X_S9_4_11).2 (by norm_num [tol, gfz, Pa, aC_11, bC_11])
lemma pass_s9_12 : S9 12 4 ≤ tol 12 6 (gfz 9 6) := le_trans (X_S9_4_12).2 (by norm_num [tol, gfz, Pa, aC_12, bC_12])
lemma pass_s9_13 : S9 13 4 ≤ tol 13 6 (gfz 9 6) := le_trans (X_S9_4_13).2 (by norm_num [tol, gfz, Pa, aC_13, bC_13])
lemma pass_s9_14 : S9 14 4 ≤ tol 14 6 (gfz 9 6) := le_trans (X_S9_4_14).2 (by norm_num [tol, gfz, Pa, aC_14, bC_14])
lemma pass_s9_15 : S9 15 4 ≤ tol 15 6 (gfz 9 6) := le_trans (X_S9_4_15).2 (by norm_num [tol, gfz, Pa, aC_15, bC_15])
theorem pass_s9 : ∀ i, S9 i 4 ≤ tol i 6 (gfz 9 6) := by
  intro i; fin_cases i
  exacts [pass_s9_0, pass_s9_1, pass_s9_2, pass_s9_3, pass_s9_4, pass_s9_5, pass_s9_6, pass_s9_7, pass_s9_8, pass_s9_9, pass_s9_10, pass_s9_11, pass_s9_12, pass_s9_13, pass_s9_14, pass_s9_15]
lemma pass_s6_0 : S6 0 10 ≤ tol 0 3 (gfz 9 3) := le_trans (X_S6_10_0).2 (by norm_num [tol, gfz, Pa, aC_0, bC_0])
lemma pass_s6_1 : S6 1 10 ≤ tol 1 3 (gfz 9 3) := le_trans (X_S6_10_1).2 (by norm_num [tol, gfz, Pa, aC_1, bC_1])
lemma pass_s6_2 : S6 2 10 ≤ tol 2 3 (gfz 9 3) := le_trans (X_S6_10_2).2 (by norm_num [tol, gfz, Pa, aC_2, bC_2])
lemma pass_s6_3 : S6 3 10 ≤ tol 3 3 (gfz 9 3) := le_trans (X_S6_10_3).2 (by norm_num [tol, gfz, Pa, aC_3, bC_3])
lemma pass_s6_4 : S6 4 10 ≤ tol 4 3 (gfz 9 3) := le_trans (X_S6_10_4).2 (by norm_num [tol, gfz, Pa, aC_4, bC_4])
lemma pass_s6_5 : S6 5 10 ≤ tol 5 3 (gfz 9 3) := le_trans (X_S6_10_5).2 (by norm_num [tol, gfz, Pa, aC_5, bC_5])
lemma pass_s6_6 : S6 6 10 ≤ tol 6 3 (gfz 9 3) := le_trans (X_S6_10_6).2 (by norm_num [tol, gfz, Pa, aC_6, bC_6])
lemma pass_s6_7 : S6 7 10 ≤ tol 7 3 (gfz 9 3) := le_trans (X_S6_10_7).2 (by norm_num [tol, gfz, Pa, aC_7, bC_7])
lemma pass_s6_8 : S6 8 10 ≤ tol 8 3 (gfz 9 3) := le_trans (X_S6_10_8).2 (by norm_num [tol, gfz, Pa, aC_8, bC_8])
lemma pass_s6_9 : S6 9 10 ≤ tol 9 3 (gfz 9 3) := le_trans (X_S6_10_9).2 (by norm_num [tol, gfz, Pa, aC_9, bC_9])
lemma pass_s6_10 : S6 10 10 ≤ tol 10 3 (gfz 9 3) := le_trans (X_S6_10_10).2 (by norm_num [tol, gfz, Pa, aC_10, bC_10])
lemma pass_s6_11 : S6 11 10 ≤ tol 11 3 (gfz 9 3) := le_trans (X_S6_10_11).2 (by norm_num [tol, gfz, Pa, aC_11, bC_11])
lemma pass_s6_12 : S6 12 10 ≤ tol 12 3 (gfz 9 3) := le_trans (X_S6_10_12).2 (by norm_num [tol, gfz, Pa, aC_12, bC_12])
lemma pass_s6_13 : S6 13 10 ≤ tol 13 3 (gfz 9 3) := le_trans (X_S6_10_13).2 (by norm_num [tol, gfz, Pa, aC_13, bC_13])
lemma pass_s6_14 : S6 14 10 ≤ tol 14 3 (gfz 9 3) := le_trans (X_S6_10_14).2 (by norm_num [tol, gfz, Pa, aC_14, bC_14])
lemma pass_s6_15 : S6 15 10 ≤ tol 15 3 (gfz 9 3) := le_trans (X_S6_10_15).2 (by norm_num [tol, gfz, Pa, aC_15, bC_15])
theorem pass_s6 : ∀ i, S6 i 10 ≤ tol i 3 (gfz 9 3) := by
  intro i; fin_cases i
  exacts [pass_s6_0, pass_s6_1, pass_s6_2, pass_s6_3, pass_s6_4, pass_s6_5, pass_s6_6, pass_s6_7, pass_s6_8, pass_s6_9, pass_s6_10, pass_s6_11, pass_s6_12, pass_s6_13, pass_s6_14, pass_s6_15]
lemma pass_s3_0 : S3 0 25 ≤ tol 0 0 0.7 := le_trans (X_S3_25_0).2 (by norm_num [tol, gfz, Pa, aC_0, bC_0])
lemma pass_s3_1 : S3 1 25 ≤ tol 1 0 0.7 := le_trans (X_S3_25_1).2 (by norm_num [tol, gfz, Pa, aC_1, bC_1])
lemma pass_s3_2 : S3 2 25 ≤ tol 2 0 0.7 := le_trans (X_S3_25_2).2 (by norm_num [tol, gfz, Pa, aC_2, bC_2])
lemma pass_s3_3 : S3 3 25 ≤ tol 3 0 0.7 := le_trans (X_S3_25_3).2 (by norm_num [tol, gfz, Pa, aC_3, bC_3])
lemma pass_s3_4 : S3 4 25 ≤ tol 4 0 0.7 := le_trans (X_S3_25_4).2 (by norm_num [tol, gfz, Pa, aC_4, bC_4])
lemma pass_s3_5 : S3 5 25 ≤ tol 5 0 0.7 := le_trans (X_S3_25_5).2 (by norm_num [tol, gfz, Pa, aC_5, bC_5])
lemma pass_s3_6 : S3 6 25 ≤ tol 6 0 0.7 := le_trans (X_S3_25_6).2 (by norm_num [tol, gfz, Pa, aC_6, bC_6])
lemma pass_s3_7 : S3 7 25 ≤ tol 7 0 0.7 := le_trans (X_S3_25_7).2 (by norm_num [tol, gfz, Pa, aC_7, bC_7])
lemma pass_s3_8 : S3 8 25 ≤ tol 8 0 0.7 := le_trans (X_S3_25_8).2 (by norm_num [tol, gfz, Pa, aC_8, bC_8])
lemma pass_s3_9 : S3 9 25 ≤ tol 9 0 0.7 := le_trans (X_S3_25_9).2 (by norm_num [tol, gfz, Pa, aC_9, bC_9])
lemma pass_s3_10 : S3 10 25 ≤ tol 10 0 0.7 := le_trans (X_S3_25_10).2 (by norm_num [tol, gfz, Pa, aC_10, bC_10])
lemma pass_s3_11 : S3 11 25 ≤ tol 11 0 0.7 := le_trans (X_S3_25_11).2 (by norm_num [tol, gfz, Pa, aC_11, bC_11])
lemma pass_s3_12 : S3 12 25 ≤ tol 12 0 0.7 := le_trans (X_S3_25_12).2 (by norm_num [tol, gfz, Pa, aC_12, bC_12])
lemma pass_s3_13 : S3 13 25 ≤ tol 13 0 0.7 := le_trans (X_S3_25_13).2 (by norm_num [tol, gfz, Pa, aC_13, bC_13])
lemma pass_s3_14 : S3 14 25 ≤ tol 14 0 0.7 := le_trans (X_S3_25_14).2 (by norm_num [tol, gfz, Pa, aC_14, bC_14])
lemma pass_s3_15 : S3 15 25 ≤ tol 15 0 0.7 := le_trans (X_S3_25_15).2 (by norm_num [tol, gfz, Pa, aC_15, bC_15])
theorem pass_s3 : ∀ i, S3 i 25 ≤ tol i 0 0.7 := by
  intro i; fin_cases i
  exacts [pass_s3_0, pass_s3_1, pass_s3_2, pass_s3_3, pass_s3_4, pass_s3_5, pass_s3_6, pass_s3_7, pass_s3_8, pass_s3_9, pass_s3_10, pass_s3_11, pass_s3_12, pass_s3_13, pass_s3_14, pass_s3_15]
lemma pass_arr12_0 : Pb 0 ≤ tol 0 12 0.3 := le_trans (X_Pb_0).2 (by norm_num [tol, gfz, Pa, aC_0, bC_0])
lemma pass_arr12_1 : Pb 1 ≤ tol 1 12 0.3 := le_trans (X_Pb_1).2 (by norm_num [tol, gfz, Pa, aC_1, bC_1])
lemma pass_arr12_2 : Pb 2 ≤ tol 2 12 0.3 := le_trans (X_Pb_2).2 (by norm_num [tol, gfz, Pa, aC_2, bC_2])
lemma pass_arr12_3 : Pb 3 ≤ tol 3 12 0.3 := le_trans (X_Pb_3).2 (by norm_num [tol, gfz, Pa, aC_3, bC_3])
lemma pass_arr12_4 : Pb 4 ≤ tol 4 12 0.3 := le_trans (X_Pb_4).2 (by norm_num [tol, gfz, Pa, aC_4, bC_4])
lemma pass_arr12_5 : Pb 5 ≤ tol 5 12 0.3 := le_trans (X_Pb_5).2 (by norm_num [tol, gfz, Pa, aC_5, bC_5])
lemma pass_arr12_6 : Pb 6 ≤ tol 6 12 0.3 := le_trans (X_Pb_6).2 (by norm_num [tol, gfz, Pa, aC_6, bC_6])
lemma pass_arr12_7 : Pb 7 ≤ tol 7 12 0.3 := le_trans (X_Pb_7).2 (by norm_num [tol, gfz, Pa, aC_7, bC_7])
lemma pass_arr12_8 : Pb 8 ≤ tol 8 12 0.3 := le_trans (X_Pb_8).2 (by norm_num [tol, gfz, Pa, aC_8, bC_8])
lemma pass_arr12_9 : Pb 9 ≤ tol 9 12 0.3 := le_trans (X_Pb_9).2 (by norm_num [tol, gfz, Pa, aC_9, bC_9])
lemma pass_arr12_10 : Pb 10 ≤ tol 10 12 0.3 := le_trans (X_Pb_10).2 (by norm_num [tol, gfz, Pa, aC_10, bC_10])
lemma pass_arr12_11 : Pb 11 ≤ tol 11 12 0.3 := le_trans (X_Pb_11).2 (by norm_num [tol, gfz, Pa, aC_11, bC_11])
lemma pass_arr12_12 : Pb 12 ≤ tol 12 12 0.3 := le_trans (X_Pb_12).2 (by norm_num [tol, gfz, Pa, aC_12, bC_12])
lemma pass_arr12_13 : Pb 13 ≤ tol 13 12 0.3 := le_trans (X_Pb_13).2 (by norm_num [tol, gfz, Pa, aC_13, bC_13])
lemma pass_arr12_14 : Pb 14 ≤ tol 14 12 0.3 := le_trans (X_Pb_14).2 (by norm_num [tol, gfz, Pa, aC_14, bC_14])
lemma pass_arr12_15 : Pb 15 ≤ tol 15 12 0.3 := le_trans (X_Pb_15).2 (by norm_num [tol, gfz, Pa, aC_15, bC_15])
theorem pass_arr12 : ∀ i, Pb i ≤ tol i 12 0.3 := by
  intro i; fin_cases i
  exacts [pass_arr12_0, pass_arr12_1, pass_arr12_2, pass_arr12_3, pass_arr12_4, pass_arr12_5, pass_arr12_6, pass_arr12_7, pass_arr12_8, pass_arr12_9, pass_arr12_10, pass_arr12_11, pass_arr12_12, pass_arr12_13, pass_arr12_14, pass_arr12_15]
lemma pass_d12_0 : D12 0 ≤ tol 0 9 (gfz 12 9) := le_trans (X_D12_0).2 (by norm_num [tol, gfz, Pa, aC_0, bC_0])
lemma pass_d12_1 : D12 1 ≤ tol 1 9 (gfz 12 9) := le_trans (X_D12_1).2 (by norm_num [tol, gfz, Pa, aC_1, bC_1])
lemma pass_d12_2 : D12 2 ≤ tol 2 9 (gfz 12 9) := le_trans (X_D12_2).2 (by norm_num [tol, gfz, Pa, aC_2, bC_2])
lemma pass_d12_3 : D12 3 ≤ tol 3 9 (gfz 12 9) := le_trans (X_D12_3).2 (by norm_num [tol, gfz, Pa, aC_3, bC_3])
lemma pass_d12_4 : D12 4 ≤ tol 4 9 (gfz 12 9) := le_trans (X_D12_4).2 (by norm_num [tol, gfz, Pa, aC_4, bC_4])
lemma pass_d12_5 : D12 5 ≤ tol 5 9 (gfz 12 9) := le_trans (X_D12_5).2 (by norm_num [tol, gfz, Pa, aC_5, bC_5])
lemma pass_d12_6 : D12 6 ≤ tol 6 9 (gfz 12 9) := le_trans (X_D12_6).2 (by norm_num [tol, gfz, Pa, aC_6, bC_6])
lemma pass_d12_7 : D12 7 ≤ tol 7 9 (gfz 12 9) := le_trans (X_D12_7).2 (by norm_num [tol, gfz, Pa, aC_7, bC_7])
lemma pass_d12_8 : D12 8 ≤ tol 8 9 (gfz 12 9) := le_trans (X_D12_8).2 (by norm_num [tol, gfz, Pa, aC_8, bC_8])
lemma pass_d12_9 : D12 9 ≤ tol 9 9 (gfz 12 9) := le_trans (X_D12_9).2 (by norm_num [tol, gfz, Pa, aC_9, bC_9])
lemma pass_d12_10 : D12 10 ≤ tol 10 9 (gfz 12 9) := le_trans (X_D12_10).2 (by norm_num [tol, gfz, Pa, aC_10, bC_10])
lemma pass_d12_11 : D12 11 ≤ tol 11 9 (gfz 12 9) := le_trans (X_D12_11).2 (by norm_num [tol, gfz, Pa, aC_11, bC_11])
lemma pass_d12_12 : D12 12 ≤ tol 12 9 (gfz 12 9) := le_trans (X_D12_12).2 (by norm_num [tol, gfz, Pa, aC_12, bC_12])
lemma pass_d12_13 : D12 13 ≤ tol 13 9 (gfz 12 9) := le_trans (X_D12_13).2 (by norm_num [tol, gfz, Pa, aC_13, bC_13])
lemma pass_d12_14 : D12 14 ≤ tol 14 9 (gfz 12 9) := le_trans (X_D12_14).2 (by norm_num [tol, gfz, Pa, aC_14, bC_14])
lemma pass_d12_15 : D12 15 ≤ tol 15 9 (gfz 12 9) := le_trans (X_D12_15).2 (by norm_num [tol, gfz, Pa, aC_15, bC_15])
theorem pass_d12 : ∀ i, D12 i ≤ tol i 9 (gfz 12 9) := by
  intro i; fin_cases i
  exacts [pass_d12_0, pass_d12_1, pass_d12_2, pass_d12_3, pass_d12_4, pass_d12_5, pass_d12_6, pass_d12_7, pass_d12_8, pass_d12_9, pass_d12_10, pass_d12_11, pass_d12_12, pass_d12_13, pass_d12_14, pass_d12_15]
lemma pass_d9_0 : D9 0 1 ≤ tol 0 6 (gfz 12 6) := le_trans (X_D9_1_0).2 (by norm_num [tol, gfz, Pa, aC_0, bC_0])
lemma pass_d9_1 : D9 1 1 ≤ tol 1 6 (gfz 12 6) := le_trans (X_D9_1_1).2 (by norm_num [tol, gfz, Pa, aC_1, bC_1])
lemma pass_d9_2 : D9 2 1 ≤ tol 2 6 (gfz 12 6) := le_trans (X_D9_1_2).2 (by norm_num [tol, gfz, Pa, aC_2, bC_2])
lemma pass_d9_3 : D9 3 1 ≤ tol 3 6 (gfz 12 6) := le_trans (X_D9_1_3).2 (by norm_num [tol, gfz, Pa, aC_3, bC_3])
lemma pass_d9_4 : D9 4 1 ≤ tol 4 6 (gfz 12 6) := le_trans (X_D9_1_4).2 (by norm_num [tol, gfz, Pa, aC_4, bC_4])
lemma pass_d9_5 : D9 5 1 ≤ tol 5 6 (gfz 12 6) := le_trans (X_D9_1_5).2 (by norm_num [tol, gfz, Pa, aC_5, bC_5])
lemma pass_d9_6 : D9 6 1 ≤ tol 6 6 (gfz 12 6) := le_trans (X_D9_1_6).2 (by norm_num [tol, gfz, Pa, aC_6, bC_6])
lemma pass_d9_7 : D9 7 1 ≤ tol 7 6 (gfz 12 6) := le_trans (X_D9_1_7).2 (by norm_num [tol, gfz, Pa, aC_7, bC_7])
lemma pass_d9_8 : D9 8 1 ≤ tol 8 6 (gfz 12 6) := le_trans (X_D9_1_8).2 (by norm_num [tol, gfz, Pa, aC_8, bC_8])
lemma pass_d9_9 : D9 9 1 ≤ tol 9 6 (gfz 12 6) := le_trans (X_D9_1_9).2 (by norm_num [tol, gfz, Pa, aC_9, bC_9])
lemma pass_d9_10 : D9 10 1 ≤ tol 10 6 (gfz 12 6) := le_trans (X_D9_1_10).2 (by norm_num [tol, gfz, Pa, aC_10, bC_10])
lemma pass_d9_11 : D9 11 1 ≤ tol 11 6 (gfz 12 6) := le_trans (X_D9_1_11).2 (by norm_num [tol, gfz, Pa, aC_11, bC_11])
lemma pass_d9_12 : D9 12 1 ≤ tol 12 6 (gfz 12 6) := le_trans (X_D9_1_12).2 (by norm_num [tol, gfz, Pa, aC_12, bC_12])
lemma pass_d9_13 : D9 13 1 ≤ tol 13 6 (gfz 12 6) := le_trans (X_D9_1_13).2 (by norm_num [tol, gfz, Pa, aC_13, bC_13])
lemma pass_d9_14 : D9 14 1 ≤ tol 14 6 (gfz 12 6) := le_trans (X_D9_1_14).2 (by norm_num [tol, gfz, Pa, aC_14, bC_14])
lemma pass_d9_15 : D9 15 1 ≤ tol 15 6 (gfz 12 6) := le_trans (X_D9_1_15).2 (by norm_num [tol, gfz, Pa, aC_15, bC_15])
theorem pass_d9 : ∀ i, D9 i 1 ≤ tol i 6 (gfz 12 6) := by
  intro i; fin_cases i
  exacts [pass_d9_0, pass_d9_1, pass_d9_2, pass_d9_3, pass_d9_4, pass_d9_5, pass_d9_6, pass_d9_7, pass_d9_8, pass_d9_9, pass_d9_10, pass_d9_11, pass_d9_12, pass_d9_13, pass_d9_14, pass_d9_15]
lemma pass_d6_0 : D6 0 10 ≤ tol 0 3 (gfz 12 3) := le_trans (X_D6_10_0).2 (by norm_num [tol, gfz, Pa, aC_0, bC_0])
lemma pass_d6_1 : D6 1 10 ≤ tol 1 3 (gfz 12 3) := le_trans (X_D6_10_1).2 (by norm_num [tol, gfz, Pa, aC_1, bC_1])
lemma pass_d6_2 : D6 2 10 ≤ tol 2 3 (gfz 12 3) := le_trans (X_D6_10_2).2 (by norm_num [tol, gfz, Pa, aC_2, bC_2])
lemma pass_d6_3 : D6 3 10 ≤ tol 3 3 (gfz 12 3) := le_trans (X_D6_10_3).2 (by norm_num [tol, gfz, Pa, aC_3, bC_3])
lemma pass_d6_4 : D6 4 10 ≤ tol 4 3 (gfz 12 3) := le_trans (X_D6_10_4).2 (by norm_num [tol, gfz, Pa, aC_4, bC_4])
lemma pass_d6_5 : D6 5 10 ≤ tol 5 3 (gfz 12 3) := le_trans (X_D6_10_5).2 (by norm_num [tol, gfz, Pa, aC_5, bC_5])
lemma pass_d6_6 : D6 6 10 ≤ tol 6 3 (gfz 12 3) := le_trans (X_D6_10_6).2 (by norm_num [tol, gfz, Pa, aC_6, bC_6])
lemma pass_d6_7 : D6 7 10 ≤ tol 7 3 (gfz 12 3) := le_trans (X_D6_10_7).2 (by norm_num [tol, gfz, Pa, aC_7, bC_7])
lemma pass_d6_8 : D6 8 10 ≤ tol 8 3 (gfz 12 3) := le_trans (X_D6_10_8).2 (by norm_num [tol, gfz, Pa, aC_8, bC_8])
lemma pass_d6_9 : D6 9 10 ≤ tol 9 3 (gfz 12 3) := le_trans (X_D6_10_9).2 (by norm_num [tol, gfz, Pa, aC_9, bC_9])
lemma pass_d6_10 : D6 10 10 ≤ tol 10 3 (gfz 12 3) := le_trans (X_D6_10_10).2 (by norm_num [tol, gfz, Pa, aC_10, bC_10])
lemma pass_d6_11 : D6 11 10 ≤ tol 11 3 (gfz 12 3) := le_trans (X_D6_10_11).2 (by norm_num [tol, gfz, Pa, aC_11, bC_11])
lemma pass_d6_12 : D6 12 10 ≤ tol 12 3 (gfz 12 3) := le_trans (X_D6_10_12).2 (by norm_num [tol, gfz, Pa, aC_12, bC_12])
lemma pass_d6_13 : D6 13 10 ≤ tol 13 3 (gfz 12 3) := le_trans (X_D6_10_13).2 (by norm_num [tol, gfz, Pa, aC_13, bC_13])
lemma pass_d6_14 : D6 14 10 ≤ tol 14 3 (gfz 12 3) := le_trans (X_D6_10_14).2 (by norm_num [tol, gfz, Pa, aC_14, bC_14])
lemma pass_d6_15 : D6 15 10 ≤ tol 15 3 (gfz 12 3) := le_trans (X_D6_10_15).2 (by norm_num [tol, gfz, Pa, aC_15, bC_15])
theorem pass_d6 : ∀ i, D6 i 10 ≤ tol i 3 (gfz 12 3) := by
  intro i; fin_cases i
  exacts [pass_d6_0, pass_d6_1, pass_d6_2, pass_d6_3, pass_d6_4, pass_d6_5, pass_d6_6, pass_d6_7, pass_d6_8, pass_d6_9, pass_d6_10, pass_d6_11, pass_d6_12, pass_d6_13, pass_d6_14, pass_d6_15]
lemma pass_d3_0 : D3 0 25 ≤ tol 0 0 0.7 := le_trans (X_D3_25_0).2 (by norm_num [tol, gfz, Pa, aC_0, bC_0])
lemma pass_d3_1 : D3 1 25 ≤ tol 1 0 0.7 := le_trans (X_D3_25_1).2 (by norm_num [tol, gfz, Pa, aC_1, bC_1])
lemma pass_d3_2 : D3 2 25 ≤ tol 2 0 0.7 := le_trans (X_D3_25_2).2 (by norm_num [tol, gfz, Pa, aC_2, bC_2])
lemma pass_d3_3 : D3 3 25 ≤ tol 3 0 0.7 := le_trans (X_D3_25_3).2 (by norm_num [tol, gfz, Pa, aC_3, bC_3])
lemma pass_d3_4 : D3 4 25 ≤ tol 4 0 0.7 := le_trans (X_D3_25_4).2 (by norm_num [tol, gfz, Pa, aC_4, bC_4])
lemma pass_d3_5 : D3 5 25 ≤ tol 5 0 0.7 := le_trans (X_D3_25_5).2 (by norm_num [tol, gfz, Pa, aC_5, bC_5])
lemma pass_d3_6 : D3 6 25 ≤ tol 6 0 0.7 := le_trans (X_D3_25_6).2 (by norm_num [tol, gfz, Pa, aC_6, bC_6])
lemma pass_d3_7 : D3 7 25 ≤ tol 7 0 0.7 := le_trans (X_D3_25_7).2 (by norm_num [tol, gfz, Pa, aC_7, bC_7])
lemma pass_d3_8 : D3 8 25 ≤ tol 8 0 0.7 := le_trans (X_D3_25_8).2 (by norm_num [tol, gfz, Pa, aC_8, bC_8])
lemma pass_d3_9 : D3 9 25 ≤ tol 9 0 0.7 := le_trans (X_D3_25_9).2 (by norm_num [tol, gfz, Pa, aC_9, bC_9])
lemma pass_d3_10 : D3 10 25 ≤ tol 10 0 0.7 := le_trans (X_D3_25_10).2 (by norm_num [tol, gfz, Pa, aC_10, bC_10])
lemma pass_d3_11 : D3 11 25 ≤ tol 11 0 0.7 := le_trans (X_D3_25_11).2 (by norm_num [tol, gfz, Pa, aC_11, bC_11])
lemma pass_d3_12 : D3 12 25 ≤ tol 12 0 0.7 := le_trans (X_D3_25_12).2 (by norm_num [tol, gfz, Pa, aC_12, bC_12])
lemma pass_d3_13 : D3 13 25 ≤ tol 13 0 0.7 := le_trans (X_D3_25_13).2 (by norm_num [tol, gfz, Pa, aC_13, bC_13])
lemma pass_d3_14 : D3 14 25 ≤ tol 14 0 0.7 := le_trans (X_D3_25_14).2 (by norm_num [tol, gfz, Pa, aC_14, bC_14])
lemma pass_d3_15 : D3 15 25 ≤ tol 15 0 0.7 := le_trans (X_D3_25_15).2 (by norm_num [tol, gfz, Pa, aC_15, bC_15])
theorem pass_d3 : ∀ i, D3 i 25 ≤ tol i 0 0.7 := by
  intro i; fin_cases i
  exacts [pass_d3_0, pass_d3_1, pass_d3_2, pass_d3_3, pass_d3_4, pass_d3_5, pass_d3_6, pass_d3_7, pass_d3_8, pass_d3_9, pass_d3_10, pass_d3_11, pass_d3_12, pass_d3_13, pass_d3_14, pass_d3_15]
lemma fail_first6 : tol 2 6 0.3 < Pb 2 := lt_of_lt_of_le (by norm_num [tol, gfz, Pa, aC_2, bC_2]) (X_Pb_2).1
lemma fail_s9 : tol 3 6 (gfz 9 6) < S9 3 3 := lt_of_lt_of_le (by norm_num [tol, gfz, Pa, aC_3, bC_3]) (X_S9_3_3).1
lemma entry_s9 : q 9 ≤ Pb 3 := le_trans (by norm_num [q, Pa]) (X_Pb_3).1
lemma fail_s6 : tol 4 3 (gfz 9 3) < S6 4 9 := lt_of_lt_of_le (by norm_num [tol, gfz, Pa, aC_4, bC_4]) (X_S6_9_4).1
lemma entry_s6 : q 6 ≤ S9 4 4 := le_trans (by norm_num [q, Pa]) (X_S9_4_4).1
lemma fail_s3 : tol 6 0 0.7 < S3 6 24 := lt_of_lt_of_le (by norm_num [tol, gfz, Pa, aC_6, bC_6]) (X_S3_24_6).1
lemma entry_s3 : q 3 ≤ S6 6 10 := le_trans (by norm_num [q, Pa]) (X_S6_10_6).1
lemma fail_d9 : tol 3 6 (gfz 12 6) < D12 3 := lt_of_lt_of_le (by norm_num [tol, gfz, Pa, aC_3, bC_3]) (X_D12_3).1
lemma fail_d6 : tol 4 3 (gfz 12 3) < D6 4 9 := lt_of_lt_of_le (by norm_num [tol, gfz, Pa, aC_4, bC_4]) (X_D6_9_4).1
lemma entry_d6 : q 6 ≤ D9 4 1 := le_trans (by norm_num [q, Pa]) (X_D9_1_4).1
lemma fail_d3 : tol 6 0 0.7 < D3 6 24 := lt_of_lt_of_le (by norm_num [tol, gfz, Pa, aC_6, bC_6]) (X_D3_24_6).1
lemma entry_d3 : q 3 ≤ D6 6 10 := le_trans (by norm_num [q, Pa]) (X_D6_10_6).1

/-! ### The two plans -/

/-- Standard planner (first stop 9 m = anchor): stops 4 / 10 / 25 min at 9 / 6 / 3 m. -/
def StdPlan : Prop :=
    (∀ i, Pb i ≤ tol i 9 0.3) ∧ (∃ i, tol i 6 0.3 < Pb i) ∧
    Greedy (fun t i => S9 i t) 6 (gfz 9 6) 4 ∧
    Greedy (fun t i => S6 i t) 3 (gfz 9 3) 10 ∧
    Greedy (fun t i => S3 i t) 0 0.7 25

/-- Deep variant: 1 min at 12 m (anchor 12), then the same planner: 0 / 1 / 10 / 25 min. -/
def DeepPlan : Prop :=
    (∀ i, Pb i ≤ tol i 12 0.3) ∧ (∀ i, D12 i ≤ tol i 9 (gfz 12 9)) ∧
    Greedy (fun t i => D9 i t) 6 (gfz 12 6) 1 ∧
    Greedy (fun t i => D6 i t) 3 (gfz 12 3) 10 ∧
    Greedy (fun t i => D3 i t) 0 0.7 25

theorem standard_plan : StdPlan := by
  refine ⟨pass_first9, ⟨_, fail_first6⟩, ?_, ?_, ?_⟩
  · exact greedy_of (fun _ _ => rfl) pass_s9 _ entry_s9 3 (by norm_num) fail_s9
  · exact greedy_of (fun _ _ => rfl) pass_s6 _ entry_s6 9 (by norm_num) fail_s6
  · exact greedy_of (fun _ _ => rfl) pass_s3 _ entry_s3 24 (by norm_num) fail_s3

theorem deep_plan : DeepPlan := by
  refine ⟨pass_arr12, pass_d12, ?_, ?_, ?_⟩
  · refine ⟨fun i => by exact_mod_cast pass_d9 i, fun j hj => ⟨3, ?_⟩⟩
    have : j = 0 := by omega
    subst this
    simpa [D9, flow] using fail_d9
  · exact greedy_of (fun _ _ => rfl) pass_d6 _ entry_d6 9 (by norm_num) fail_d6
  · exact greedy_of (fun _ _ => rfl) pass_d3 _ entry_d3 24 (by norm_num) fail_d3

/-- **Anchor paradox, 16 compartments.** The deep variant is GF-compliant under its own anchor and
its total stop time (1 + 0 + 1 + 10 + 25 = 37 min) is shorter than the standard plan's
(4 + 10 + 25 = 39 min). -/
theorem anchor_paradox_16 : StdPlan ∧ DeepPlan ∧ (1 + 0 + 1 + 10 + 25 : ℕ) < 4 + 10 + 25 :=
  ⟨standard_plan, deep_plan, by norm_num⟩

end Marsh.P16

