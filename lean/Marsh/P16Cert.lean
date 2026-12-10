import Marsh.P16

/-!
# Anchor-free normalisation: the certified constant GF of the two plans

With a constant gradient factor the ceiling depends on depth only (Marsh's setting), so no
anchor can be declared. The smallest constant GF a plan complies with at every instant is
bracketed for both plans: standard in `(0.6911, 0.6912]`, deep variant in `(0.6990, 0.6991]`.
The deep variant's time saving is bought with strictly more supersaturation.
-/

open Real

namespace Marsh.P16

/-- Constant-GF compliance at the arrival events of the standard plan. -/
def StdConst (g : ℝ) : Prop :=
  (∀ i, Pb i ≤ tol i 9 g) ∧ (∀ i, S9 i 4 ≤ tol i 6 g) ∧ (∀ i, S6 i 10 ≤ tol i 3 g) ∧
    (∀ i, S3 i 25 ≤ tol i 0 g)

/-- Constant-GF compliance at the arrival events of the deep variant. -/
def DeepConst (g : ℝ) : Prop :=
  (∀ i, Pb i ≤ tol i 12 g) ∧ (∀ i, D12 i ≤ tol i 9 g) ∧ (∀ i, D9 i 1 ≤ tol i 6 g) ∧
    (∀ i, D6 i 10 ≤ tol i 3 g) ∧ (∀ i, D3 i 25 ≤ tol i 0 g)

/-- Arrival compliance gives compliance throughout every stop (instantaneous travel). -/
theorem StdConst.all_instants {g : ℝ} (hg : 0 ≤ g) (h : StdConst g) {t : ℝ} (ht : 0 ≤ t) :
    (∀ i, S9 i t ≤ tol i 9 g) ∧ (∀ i, S6 i t ≤ tol i 6 g) ∧ (∀ i, S3 i t ≤ tol i 3 g) :=
  ⟨hold_ok ht h.1 (fun i => q_le_tol i (by norm_num) hg),
   hold_ok ht h.2.1 (fun i => q_le_tol i (by norm_num) hg),
   hold_ok ht h.2.2.1 (fun i => q_le_tol i (by norm_num) hg)⟩

theorem DeepConst.all_instants {g : ℝ} (hg : 0 ≤ g) (h : DeepConst g) {t : ℝ} (ht : 0 ≤ t) :
    (∀ i, D9 i t ≤ tol i 9 g) ∧ (∀ i, D6 i t ≤ tol i 6 g) ∧ (∀ i, D3 i t ≤ tol i 3 g) :=
  ⟨hold_ok ht h.2.1 (fun i => q_le_tol i (by norm_num) hg),
   hold_ok ht h.2.2.1 (fun i => q_le_tol i (by norm_num) hg),
   hold_ok ht h.2.2.2.1 (fun i => q_le_tol i (by norm_num) hg)⟩

lemma c_std0_0 : Pb 0 ≤ tol 0 9 0.6912 := le_trans (X_Pb_0).2 (by norm_num [tol, Pa, aC_0, bC_0])
lemma c_std0_1 : Pb 1 ≤ tol 1 9 0.6912 := le_trans (X_Pb_1).2 (by norm_num [tol, Pa, aC_1, bC_1])
lemma c_std0_2 : Pb 2 ≤ tol 2 9 0.6912 := le_trans (X_Pb_2).2 (by norm_num [tol, Pa, aC_2, bC_2])
lemma c_std0_3 : Pb 3 ≤ tol 3 9 0.6912 := le_trans (X_Pb_3).2 (by norm_num [tol, Pa, aC_3, bC_3])
lemma c_std0_4 : Pb 4 ≤ tol 4 9 0.6912 := le_trans (X_Pb_4).2 (by norm_num [tol, Pa, aC_4, bC_4])
lemma c_std0_5 : Pb 5 ≤ tol 5 9 0.6912 := le_trans (X_Pb_5).2 (by norm_num [tol, Pa, aC_5, bC_5])
lemma c_std0_6 : Pb 6 ≤ tol 6 9 0.6912 := le_trans (X_Pb_6).2 (by norm_num [tol, Pa, aC_6, bC_6])
lemma c_std0_7 : Pb 7 ≤ tol 7 9 0.6912 := le_trans (X_Pb_7).2 (by norm_num [tol, Pa, aC_7, bC_7])
lemma c_std0_8 : Pb 8 ≤ tol 8 9 0.6912 := le_trans (X_Pb_8).2 (by norm_num [tol, Pa, aC_8, bC_8])
lemma c_std0_9 : Pb 9 ≤ tol 9 9 0.6912 := le_trans (X_Pb_9).2 (by norm_num [tol, Pa, aC_9, bC_9])
lemma c_std0_10 : Pb 10 ≤ tol 10 9 0.6912 := le_trans (X_Pb_10).2 (by norm_num [tol, Pa, aC_10, bC_10])
lemma c_std0_11 : Pb 11 ≤ tol 11 9 0.6912 := le_trans (X_Pb_11).2 (by norm_num [tol, Pa, aC_11, bC_11])
lemma c_std0_12 : Pb 12 ≤ tol 12 9 0.6912 := le_trans (X_Pb_12).2 (by norm_num [tol, Pa, aC_12, bC_12])
lemma c_std0_13 : Pb 13 ≤ tol 13 9 0.6912 := le_trans (X_Pb_13).2 (by norm_num [tol, Pa, aC_13, bC_13])
lemma c_std0_14 : Pb 14 ≤ tol 14 9 0.6912 := le_trans (X_Pb_14).2 (by norm_num [tol, Pa, aC_14, bC_14])
lemma c_std0_15 : Pb 15 ≤ tol 15 9 0.6912 := le_trans (X_Pb_15).2 (by norm_num [tol, Pa, aC_15, bC_15])
lemma c_std0 : ∀ i, Pb i ≤ tol i 9 0.6912 := by
  intro i; fin_cases i
  exacts [c_std0_0, c_std0_1, c_std0_2, c_std0_3, c_std0_4, c_std0_5, c_std0_6, c_std0_7, c_std0_8, c_std0_9, c_std0_10, c_std0_11, c_std0_12, c_std0_13, c_std0_14, c_std0_15]
lemma c_std1_0 : S9 0 4 ≤ tol 0 6 0.6912 := le_trans (X_S9_4_0).2 (by norm_num [tol, Pa, aC_0, bC_0])
lemma c_std1_1 : S9 1 4 ≤ tol 1 6 0.6912 := le_trans (X_S9_4_1).2 (by norm_num [tol, Pa, aC_1, bC_1])
lemma c_std1_2 : S9 2 4 ≤ tol 2 6 0.6912 := le_trans (X_S9_4_2).2 (by norm_num [tol, Pa, aC_2, bC_2])
lemma c_std1_3 : S9 3 4 ≤ tol 3 6 0.6912 := le_trans (X_S9_4_3).2 (by norm_num [tol, Pa, aC_3, bC_3])
lemma c_std1_4 : S9 4 4 ≤ tol 4 6 0.6912 := le_trans (X_S9_4_4).2 (by norm_num [tol, Pa, aC_4, bC_4])
lemma c_std1_5 : S9 5 4 ≤ tol 5 6 0.6912 := le_trans (X_S9_4_5).2 (by norm_num [tol, Pa, aC_5, bC_5])
lemma c_std1_6 : S9 6 4 ≤ tol 6 6 0.6912 := le_trans (X_S9_4_6).2 (by norm_num [tol, Pa, aC_6, bC_6])
lemma c_std1_7 : S9 7 4 ≤ tol 7 6 0.6912 := le_trans (X_S9_4_7).2 (by norm_num [tol, Pa, aC_7, bC_7])
lemma c_std1_8 : S9 8 4 ≤ tol 8 6 0.6912 := le_trans (X_S9_4_8).2 (by norm_num [tol, Pa, aC_8, bC_8])
lemma c_std1_9 : S9 9 4 ≤ tol 9 6 0.6912 := le_trans (X_S9_4_9).2 (by norm_num [tol, Pa, aC_9, bC_9])
lemma c_std1_10 : S9 10 4 ≤ tol 10 6 0.6912 := le_trans (X_S9_4_10).2 (by norm_num [tol, Pa, aC_10, bC_10])
lemma c_std1_11 : S9 11 4 ≤ tol 11 6 0.6912 := le_trans (X_S9_4_11).2 (by norm_num [tol, Pa, aC_11, bC_11])
lemma c_std1_12 : S9 12 4 ≤ tol 12 6 0.6912 := le_trans (X_S9_4_12).2 (by norm_num [tol, Pa, aC_12, bC_12])
lemma c_std1_13 : S9 13 4 ≤ tol 13 6 0.6912 := le_trans (X_S9_4_13).2 (by norm_num [tol, Pa, aC_13, bC_13])
lemma c_std1_14 : S9 14 4 ≤ tol 14 6 0.6912 := le_trans (X_S9_4_14).2 (by norm_num [tol, Pa, aC_14, bC_14])
lemma c_std1_15 : S9 15 4 ≤ tol 15 6 0.6912 := le_trans (X_S9_4_15).2 (by norm_num [tol, Pa, aC_15, bC_15])
lemma c_std1 : ∀ i, S9 i 4 ≤ tol i 6 0.6912 := by
  intro i; fin_cases i
  exacts [c_std1_0, c_std1_1, c_std1_2, c_std1_3, c_std1_4, c_std1_5, c_std1_6, c_std1_7, c_std1_8, c_std1_9, c_std1_10, c_std1_11, c_std1_12, c_std1_13, c_std1_14, c_std1_15]
lemma c_std2_0 : S6 0 10 ≤ tol 0 3 0.6912 := le_trans (X_S6_10_0).2 (by norm_num [tol, Pa, aC_0, bC_0])
lemma c_std2_1 : S6 1 10 ≤ tol 1 3 0.6912 := le_trans (X_S6_10_1).2 (by norm_num [tol, Pa, aC_1, bC_1])
lemma c_std2_2 : S6 2 10 ≤ tol 2 3 0.6912 := le_trans (X_S6_10_2).2 (by norm_num [tol, Pa, aC_2, bC_2])
lemma c_std2_3 : S6 3 10 ≤ tol 3 3 0.6912 := le_trans (X_S6_10_3).2 (by norm_num [tol, Pa, aC_3, bC_3])
lemma c_std2_4 : S6 4 10 ≤ tol 4 3 0.6912 := le_trans (X_S6_10_4).2 (by norm_num [tol, Pa, aC_4, bC_4])
lemma c_std2_5 : S6 5 10 ≤ tol 5 3 0.6912 := le_trans (X_S6_10_5).2 (by norm_num [tol, Pa, aC_5, bC_5])
lemma c_std2_6 : S6 6 10 ≤ tol 6 3 0.6912 := le_trans (X_S6_10_6).2 (by norm_num [tol, Pa, aC_6, bC_6])
lemma c_std2_7 : S6 7 10 ≤ tol 7 3 0.6912 := le_trans (X_S6_10_7).2 (by norm_num [tol, Pa, aC_7, bC_7])
lemma c_std2_8 : S6 8 10 ≤ tol 8 3 0.6912 := le_trans (X_S6_10_8).2 (by norm_num [tol, Pa, aC_8, bC_8])
lemma c_std2_9 : S6 9 10 ≤ tol 9 3 0.6912 := le_trans (X_S6_10_9).2 (by norm_num [tol, Pa, aC_9, bC_9])
lemma c_std2_10 : S6 10 10 ≤ tol 10 3 0.6912 := le_trans (X_S6_10_10).2 (by norm_num [tol, Pa, aC_10, bC_10])
lemma c_std2_11 : S6 11 10 ≤ tol 11 3 0.6912 := le_trans (X_S6_10_11).2 (by norm_num [tol, Pa, aC_11, bC_11])
lemma c_std2_12 : S6 12 10 ≤ tol 12 3 0.6912 := le_trans (X_S6_10_12).2 (by norm_num [tol, Pa, aC_12, bC_12])
lemma c_std2_13 : S6 13 10 ≤ tol 13 3 0.6912 := le_trans (X_S6_10_13).2 (by norm_num [tol, Pa, aC_13, bC_13])
lemma c_std2_14 : S6 14 10 ≤ tol 14 3 0.6912 := le_trans (X_S6_10_14).2 (by norm_num [tol, Pa, aC_14, bC_14])
lemma c_std2_15 : S6 15 10 ≤ tol 15 3 0.6912 := le_trans (X_S6_10_15).2 (by norm_num [tol, Pa, aC_15, bC_15])
lemma c_std2 : ∀ i, S6 i 10 ≤ tol i 3 0.6912 := by
  intro i; fin_cases i
  exacts [c_std2_0, c_std2_1, c_std2_2, c_std2_3, c_std2_4, c_std2_5, c_std2_6, c_std2_7, c_std2_8, c_std2_9, c_std2_10, c_std2_11, c_std2_12, c_std2_13, c_std2_14, c_std2_15]
lemma c_std3_0 : S3 0 25 ≤ tol 0 0 0.6912 := le_trans (X_S3_25_0).2 (by norm_num [tol, Pa, aC_0, bC_0])
lemma c_std3_1 : S3 1 25 ≤ tol 1 0 0.6912 := le_trans (X_S3_25_1).2 (by norm_num [tol, Pa, aC_1, bC_1])
lemma c_std3_2 : S3 2 25 ≤ tol 2 0 0.6912 := le_trans (X_S3_25_2).2 (by norm_num [tol, Pa, aC_2, bC_2])
lemma c_std3_3 : S3 3 25 ≤ tol 3 0 0.6912 := le_trans (X_S3_25_3).2 (by norm_num [tol, Pa, aC_3, bC_3])
lemma c_std3_4 : S3 4 25 ≤ tol 4 0 0.6912 := le_trans (X_S3_25_4).2 (by norm_num [tol, Pa, aC_4, bC_4])
lemma c_std3_5 : S3 5 25 ≤ tol 5 0 0.6912 := le_trans (X_S3_25_5).2 (by norm_num [tol, Pa, aC_5, bC_5])
lemma c_std3_6 : S3 6 25 ≤ tol 6 0 0.6912 := le_trans (X_S3_25_6).2 (by norm_num [tol, Pa, aC_6, bC_6])
lemma c_std3_7 : S3 7 25 ≤ tol 7 0 0.6912 := le_trans (X_S3_25_7).2 (by norm_num [tol, Pa, aC_7, bC_7])
lemma c_std3_8 : S3 8 25 ≤ tol 8 0 0.6912 := le_trans (X_S3_25_8).2 (by norm_num [tol, Pa, aC_8, bC_8])
lemma c_std3_9 : S3 9 25 ≤ tol 9 0 0.6912 := le_trans (X_S3_25_9).2 (by norm_num [tol, Pa, aC_9, bC_9])
lemma c_std3_10 : S3 10 25 ≤ tol 10 0 0.6912 := le_trans (X_S3_25_10).2 (by norm_num [tol, Pa, aC_10, bC_10])
lemma c_std3_11 : S3 11 25 ≤ tol 11 0 0.6912 := le_trans (X_S3_25_11).2 (by norm_num [tol, Pa, aC_11, bC_11])
lemma c_std3_12 : S3 12 25 ≤ tol 12 0 0.6912 := le_trans (X_S3_25_12).2 (by norm_num [tol, Pa, aC_12, bC_12])
lemma c_std3_13 : S3 13 25 ≤ tol 13 0 0.6912 := le_trans (X_S3_25_13).2 (by norm_num [tol, Pa, aC_13, bC_13])
lemma c_std3_14 : S3 14 25 ≤ tol 14 0 0.6912 := le_trans (X_S3_25_14).2 (by norm_num [tol, Pa, aC_14, bC_14])
lemma c_std3_15 : S3 15 25 ≤ tol 15 0 0.6912 := le_trans (X_S3_25_15).2 (by norm_num [tol, Pa, aC_15, bC_15])
lemma c_std3 : ∀ i, S3 i 25 ≤ tol i 0 0.6912 := by
  intro i; fin_cases i
  exacts [c_std3_0, c_std3_1, c_std3_2, c_std3_3, c_std3_4, c_std3_5, c_std3_6, c_std3_7, c_std3_8, c_std3_9, c_std3_10, c_std3_11, c_std3_12, c_std3_13, c_std3_14, c_std3_15]
lemma c_deep0_0 : Pb 0 ≤ tol 0 12 0.6991 := le_trans (X_Pb_0).2 (by norm_num [tol, Pa, aC_0, bC_0])
lemma c_deep0_1 : Pb 1 ≤ tol 1 12 0.6991 := le_trans (X_Pb_1).2 (by norm_num [tol, Pa, aC_1, bC_1])
lemma c_deep0_2 : Pb 2 ≤ tol 2 12 0.6991 := le_trans (X_Pb_2).2 (by norm_num [tol, Pa, aC_2, bC_2])
lemma c_deep0_3 : Pb 3 ≤ tol 3 12 0.6991 := le_trans (X_Pb_3).2 (by norm_num [tol, Pa, aC_3, bC_3])
lemma c_deep0_4 : Pb 4 ≤ tol 4 12 0.6991 := le_trans (X_Pb_4).2 (by norm_num [tol, Pa, aC_4, bC_4])
lemma c_deep0_5 : Pb 5 ≤ tol 5 12 0.6991 := le_trans (X_Pb_5).2 (by norm_num [tol, Pa, aC_5, bC_5])
lemma c_deep0_6 : Pb 6 ≤ tol 6 12 0.6991 := le_trans (X_Pb_6).2 (by norm_num [tol, Pa, aC_6, bC_6])
lemma c_deep0_7 : Pb 7 ≤ tol 7 12 0.6991 := le_trans (X_Pb_7).2 (by norm_num [tol, Pa, aC_7, bC_7])
lemma c_deep0_8 : Pb 8 ≤ tol 8 12 0.6991 := le_trans (X_Pb_8).2 (by norm_num [tol, Pa, aC_8, bC_8])
lemma c_deep0_9 : Pb 9 ≤ tol 9 12 0.6991 := le_trans (X_Pb_9).2 (by norm_num [tol, Pa, aC_9, bC_9])
lemma c_deep0_10 : Pb 10 ≤ tol 10 12 0.6991 := le_trans (X_Pb_10).2 (by norm_num [tol, Pa, aC_10, bC_10])
lemma c_deep0_11 : Pb 11 ≤ tol 11 12 0.6991 := le_trans (X_Pb_11).2 (by norm_num [tol, Pa, aC_11, bC_11])
lemma c_deep0_12 : Pb 12 ≤ tol 12 12 0.6991 := le_trans (X_Pb_12).2 (by norm_num [tol, Pa, aC_12, bC_12])
lemma c_deep0_13 : Pb 13 ≤ tol 13 12 0.6991 := le_trans (X_Pb_13).2 (by norm_num [tol, Pa, aC_13, bC_13])
lemma c_deep0_14 : Pb 14 ≤ tol 14 12 0.6991 := le_trans (X_Pb_14).2 (by norm_num [tol, Pa, aC_14, bC_14])
lemma c_deep0_15 : Pb 15 ≤ tol 15 12 0.6991 := le_trans (X_Pb_15).2 (by norm_num [tol, Pa, aC_15, bC_15])
lemma c_deep0 : ∀ i, Pb i ≤ tol i 12 0.6991 := by
  intro i; fin_cases i
  exacts [c_deep0_0, c_deep0_1, c_deep0_2, c_deep0_3, c_deep0_4, c_deep0_5, c_deep0_6, c_deep0_7, c_deep0_8, c_deep0_9, c_deep0_10, c_deep0_11, c_deep0_12, c_deep0_13, c_deep0_14, c_deep0_15]
lemma c_deep1_0 : D12 0 ≤ tol 0 9 0.6991 := le_trans (X_D12_0).2 (by norm_num [tol, Pa, aC_0, bC_0])
lemma c_deep1_1 : D12 1 ≤ tol 1 9 0.6991 := le_trans (X_D12_1).2 (by norm_num [tol, Pa, aC_1, bC_1])
lemma c_deep1_2 : D12 2 ≤ tol 2 9 0.6991 := le_trans (X_D12_2).2 (by norm_num [tol, Pa, aC_2, bC_2])
lemma c_deep1_3 : D12 3 ≤ tol 3 9 0.6991 := le_trans (X_D12_3).2 (by norm_num [tol, Pa, aC_3, bC_3])
lemma c_deep1_4 : D12 4 ≤ tol 4 9 0.6991 := le_trans (X_D12_4).2 (by norm_num [tol, Pa, aC_4, bC_4])
lemma c_deep1_5 : D12 5 ≤ tol 5 9 0.6991 := le_trans (X_D12_5).2 (by norm_num [tol, Pa, aC_5, bC_5])
lemma c_deep1_6 : D12 6 ≤ tol 6 9 0.6991 := le_trans (X_D12_6).2 (by norm_num [tol, Pa, aC_6, bC_6])
lemma c_deep1_7 : D12 7 ≤ tol 7 9 0.6991 := le_trans (X_D12_7).2 (by norm_num [tol, Pa, aC_7, bC_7])
lemma c_deep1_8 : D12 8 ≤ tol 8 9 0.6991 := le_trans (X_D12_8).2 (by norm_num [tol, Pa, aC_8, bC_8])
lemma c_deep1_9 : D12 9 ≤ tol 9 9 0.6991 := le_trans (X_D12_9).2 (by norm_num [tol, Pa, aC_9, bC_9])
lemma c_deep1_10 : D12 10 ≤ tol 10 9 0.6991 := le_trans (X_D12_10).2 (by norm_num [tol, Pa, aC_10, bC_10])
lemma c_deep1_11 : D12 11 ≤ tol 11 9 0.6991 := le_trans (X_D12_11).2 (by norm_num [tol, Pa, aC_11, bC_11])
lemma c_deep1_12 : D12 12 ≤ tol 12 9 0.6991 := le_trans (X_D12_12).2 (by norm_num [tol, Pa, aC_12, bC_12])
lemma c_deep1_13 : D12 13 ≤ tol 13 9 0.6991 := le_trans (X_D12_13).2 (by norm_num [tol, Pa, aC_13, bC_13])
lemma c_deep1_14 : D12 14 ≤ tol 14 9 0.6991 := le_trans (X_D12_14).2 (by norm_num [tol, Pa, aC_14, bC_14])
lemma c_deep1_15 : D12 15 ≤ tol 15 9 0.6991 := le_trans (X_D12_15).2 (by norm_num [tol, Pa, aC_15, bC_15])
lemma c_deep1 : ∀ i, D12 i ≤ tol i 9 0.6991 := by
  intro i; fin_cases i
  exacts [c_deep1_0, c_deep1_1, c_deep1_2, c_deep1_3, c_deep1_4, c_deep1_5, c_deep1_6, c_deep1_7, c_deep1_8, c_deep1_9, c_deep1_10, c_deep1_11, c_deep1_12, c_deep1_13, c_deep1_14, c_deep1_15]
lemma c_deep2_0 : D9 0 1 ≤ tol 0 6 0.6991 := le_trans (X_D9_1_0).2 (by norm_num [tol, Pa, aC_0, bC_0])
lemma c_deep2_1 : D9 1 1 ≤ tol 1 6 0.6991 := le_trans (X_D9_1_1).2 (by norm_num [tol, Pa, aC_1, bC_1])
lemma c_deep2_2 : D9 2 1 ≤ tol 2 6 0.6991 := le_trans (X_D9_1_2).2 (by norm_num [tol, Pa, aC_2, bC_2])
lemma c_deep2_3 : D9 3 1 ≤ tol 3 6 0.6991 := le_trans (X_D9_1_3).2 (by norm_num [tol, Pa, aC_3, bC_3])
lemma c_deep2_4 : D9 4 1 ≤ tol 4 6 0.6991 := le_trans (X_D9_1_4).2 (by norm_num [tol, Pa, aC_4, bC_4])
lemma c_deep2_5 : D9 5 1 ≤ tol 5 6 0.6991 := le_trans (X_D9_1_5).2 (by norm_num [tol, Pa, aC_5, bC_5])
lemma c_deep2_6 : D9 6 1 ≤ tol 6 6 0.6991 := le_trans (X_D9_1_6).2 (by norm_num [tol, Pa, aC_6, bC_6])
lemma c_deep2_7 : D9 7 1 ≤ tol 7 6 0.6991 := le_trans (X_D9_1_7).2 (by norm_num [tol, Pa, aC_7, bC_7])
lemma c_deep2_8 : D9 8 1 ≤ tol 8 6 0.6991 := le_trans (X_D9_1_8).2 (by norm_num [tol, Pa, aC_8, bC_8])
lemma c_deep2_9 : D9 9 1 ≤ tol 9 6 0.6991 := le_trans (X_D9_1_9).2 (by norm_num [tol, Pa, aC_9, bC_9])
lemma c_deep2_10 : D9 10 1 ≤ tol 10 6 0.6991 := le_trans (X_D9_1_10).2 (by norm_num [tol, Pa, aC_10, bC_10])
lemma c_deep2_11 : D9 11 1 ≤ tol 11 6 0.6991 := le_trans (X_D9_1_11).2 (by norm_num [tol, Pa, aC_11, bC_11])
lemma c_deep2_12 : D9 12 1 ≤ tol 12 6 0.6991 := le_trans (X_D9_1_12).2 (by norm_num [tol, Pa, aC_12, bC_12])
lemma c_deep2_13 : D9 13 1 ≤ tol 13 6 0.6991 := le_trans (X_D9_1_13).2 (by norm_num [tol, Pa, aC_13, bC_13])
lemma c_deep2_14 : D9 14 1 ≤ tol 14 6 0.6991 := le_trans (X_D9_1_14).2 (by norm_num [tol, Pa, aC_14, bC_14])
lemma c_deep2_15 : D9 15 1 ≤ tol 15 6 0.6991 := le_trans (X_D9_1_15).2 (by norm_num [tol, Pa, aC_15, bC_15])
lemma c_deep2 : ∀ i, D9 i 1 ≤ tol i 6 0.6991 := by
  intro i; fin_cases i
  exacts [c_deep2_0, c_deep2_1, c_deep2_2, c_deep2_3, c_deep2_4, c_deep2_5, c_deep2_6, c_deep2_7, c_deep2_8, c_deep2_9, c_deep2_10, c_deep2_11, c_deep2_12, c_deep2_13, c_deep2_14, c_deep2_15]
lemma c_deep3_0 : D6 0 10 ≤ tol 0 3 0.6991 := le_trans (X_D6_10_0).2 (by norm_num [tol, Pa, aC_0, bC_0])
lemma c_deep3_1 : D6 1 10 ≤ tol 1 3 0.6991 := le_trans (X_D6_10_1).2 (by norm_num [tol, Pa, aC_1, bC_1])
lemma c_deep3_2 : D6 2 10 ≤ tol 2 3 0.6991 := le_trans (X_D6_10_2).2 (by norm_num [tol, Pa, aC_2, bC_2])
lemma c_deep3_3 : D6 3 10 ≤ tol 3 3 0.6991 := le_trans (X_D6_10_3).2 (by norm_num [tol, Pa, aC_3, bC_3])
lemma c_deep3_4 : D6 4 10 ≤ tol 4 3 0.6991 := le_trans (X_D6_10_4).2 (by norm_num [tol, Pa, aC_4, bC_4])
lemma c_deep3_5 : D6 5 10 ≤ tol 5 3 0.6991 := le_trans (X_D6_10_5).2 (by norm_num [tol, Pa, aC_5, bC_5])
lemma c_deep3_6 : D6 6 10 ≤ tol 6 3 0.6991 := le_trans (X_D6_10_6).2 (by norm_num [tol, Pa, aC_6, bC_6])
lemma c_deep3_7 : D6 7 10 ≤ tol 7 3 0.6991 := le_trans (X_D6_10_7).2 (by norm_num [tol, Pa, aC_7, bC_7])
lemma c_deep3_8 : D6 8 10 ≤ tol 8 3 0.6991 := le_trans (X_D6_10_8).2 (by norm_num [tol, Pa, aC_8, bC_8])
lemma c_deep3_9 : D6 9 10 ≤ tol 9 3 0.6991 := le_trans (X_D6_10_9).2 (by norm_num [tol, Pa, aC_9, bC_9])
lemma c_deep3_10 : D6 10 10 ≤ tol 10 3 0.6991 := le_trans (X_D6_10_10).2 (by norm_num [tol, Pa, aC_10, bC_10])
lemma c_deep3_11 : D6 11 10 ≤ tol 11 3 0.6991 := le_trans (X_D6_10_11).2 (by norm_num [tol, Pa, aC_11, bC_11])
lemma c_deep3_12 : D6 12 10 ≤ tol 12 3 0.6991 := le_trans (X_D6_10_12).2 (by norm_num [tol, Pa, aC_12, bC_12])
lemma c_deep3_13 : D6 13 10 ≤ tol 13 3 0.6991 := le_trans (X_D6_10_13).2 (by norm_num [tol, Pa, aC_13, bC_13])
lemma c_deep3_14 : D6 14 10 ≤ tol 14 3 0.6991 := le_trans (X_D6_10_14).2 (by norm_num [tol, Pa, aC_14, bC_14])
lemma c_deep3_15 : D6 15 10 ≤ tol 15 3 0.6991 := le_trans (X_D6_10_15).2 (by norm_num [tol, Pa, aC_15, bC_15])
lemma c_deep3 : ∀ i, D6 i 10 ≤ tol i 3 0.6991 := by
  intro i; fin_cases i
  exacts [c_deep3_0, c_deep3_1, c_deep3_2, c_deep3_3, c_deep3_4, c_deep3_5, c_deep3_6, c_deep3_7, c_deep3_8, c_deep3_9, c_deep3_10, c_deep3_11, c_deep3_12, c_deep3_13, c_deep3_14, c_deep3_15]
lemma c_deep4_0 : D3 0 25 ≤ tol 0 0 0.6991 := le_trans (X_D3_25_0).2 (by norm_num [tol, Pa, aC_0, bC_0])
lemma c_deep4_1 : D3 1 25 ≤ tol 1 0 0.6991 := le_trans (X_D3_25_1).2 (by norm_num [tol, Pa, aC_1, bC_1])
lemma c_deep4_2 : D3 2 25 ≤ tol 2 0 0.6991 := le_trans (X_D3_25_2).2 (by norm_num [tol, Pa, aC_2, bC_2])
lemma c_deep4_3 : D3 3 25 ≤ tol 3 0 0.6991 := le_trans (X_D3_25_3).2 (by norm_num [tol, Pa, aC_3, bC_3])
lemma c_deep4_4 : D3 4 25 ≤ tol 4 0 0.6991 := le_trans (X_D3_25_4).2 (by norm_num [tol, Pa, aC_4, bC_4])
lemma c_deep4_5 : D3 5 25 ≤ tol 5 0 0.6991 := le_trans (X_D3_25_5).2 (by norm_num [tol, Pa, aC_5, bC_5])
lemma c_deep4_6 : D3 6 25 ≤ tol 6 0 0.6991 := le_trans (X_D3_25_6).2 (by norm_num [tol, Pa, aC_6, bC_6])
lemma c_deep4_7 : D3 7 25 ≤ tol 7 0 0.6991 := le_trans (X_D3_25_7).2 (by norm_num [tol, Pa, aC_7, bC_7])
lemma c_deep4_8 : D3 8 25 ≤ tol 8 0 0.6991 := le_trans (X_D3_25_8).2 (by norm_num [tol, Pa, aC_8, bC_8])
lemma c_deep4_9 : D3 9 25 ≤ tol 9 0 0.6991 := le_trans (X_D3_25_9).2 (by norm_num [tol, Pa, aC_9, bC_9])
lemma c_deep4_10 : D3 10 25 ≤ tol 10 0 0.6991 := le_trans (X_D3_25_10).2 (by norm_num [tol, Pa, aC_10, bC_10])
lemma c_deep4_11 : D3 11 25 ≤ tol 11 0 0.6991 := le_trans (X_D3_25_11).2 (by norm_num [tol, Pa, aC_11, bC_11])
lemma c_deep4_12 : D3 12 25 ≤ tol 12 0 0.6991 := le_trans (X_D3_25_12).2 (by norm_num [tol, Pa, aC_12, bC_12])
lemma c_deep4_13 : D3 13 25 ≤ tol 13 0 0.6991 := le_trans (X_D3_25_13).2 (by norm_num [tol, Pa, aC_13, bC_13])
lemma c_deep4_14 : D3 14 25 ≤ tol 14 0 0.6991 := le_trans (X_D3_25_14).2 (by norm_num [tol, Pa, aC_14, bC_14])
lemma c_deep4_15 : D3 15 25 ≤ tol 15 0 0.6991 := le_trans (X_D3_25_15).2 (by norm_num [tol, Pa, aC_15, bC_15])
lemma c_deep4 : ∀ i, D3 i 25 ≤ tol i 0 0.6991 := by
  intro i; fin_cases i
  exacts [c_deep4_0, c_deep4_1, c_deep4_2, c_deep4_3, c_deep4_4, c_deep4_5, c_deep4_6, c_deep4_7, c_deep4_8, c_deep4_9, c_deep4_10, c_deep4_11, c_deep4_12, c_deep4_13, c_deep4_14, c_deep4_15]
lemma v_std : tol 6 0 0.6911 < S3 6 25 := lt_of_lt_of_le (by norm_num [tol, Pa, aC_6, bC_6]) (X_S3_25_6).1
lemma v_deep : tol 6 0 0.6990 < D3 6 25 := lt_of_lt_of_le (by norm_num [tol, Pa, aC_6, bC_6]) (X_D3_25_6).1

theorem std_certGF : StdConst 0.6912 ∧ ¬ StdConst 0.6911 :=
  ⟨⟨c_std0, c_std1, c_std2, c_std3⟩, fun h => absurd (h.2.2.2 _) (not_le.mpr v_std)⟩

theorem deep_certGF : DeepConst 0.6991 ∧ ¬ DeepConst 0.6990 :=
  ⟨⟨c_deep0, c_deep1, c_deep2, c_deep3, c_deep4⟩, fun h => absurd (h.2.2.2.2 _) (not_le.mpr v_deep)⟩

/-- **Normalisation.** Some constant GF (e.g. 0.6912) is met by the standard plan at every instant
and violated by the deep variant: measured anchor-free, the shorter plan is less conservative. -/
theorem paradox_normalised : StdConst 0.6912 ∧ ¬ DeepConst 0.6912 := by
  refine ⟨std_certGF.1, fun h => ?_⟩
  have := h.2.2.2.2 6
  have hv := v_deep
  have : tol 6 0 0.6990 ≤ tol 6 0 0.6912 := by
    linarith
  norm_num [tol, Pa, aC_6, bC_6] at this

/-- At its arrival at 3 m the deep variant exceeds the standard plan's own GF line there
(`gfz 9 3 = 0.5667`), by compartment 5. -/
theorem deep_breaks_std_line : tol 4 3 (gfz 9 3) < D6 4 10 :=
  lt_of_lt_of_le (by norm_num [tol, gfz, Pa, aC_4, bC_4]) (X_D6_10_4).1

end Marsh.P16

