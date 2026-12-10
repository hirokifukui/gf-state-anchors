import Marsh.P16Core

open Real

namespace Marsh.P16

lemma kk_0 : kk 0 = log 2 / 5 := by simp [kk, ht]
lemma E_0_1 : 0.87055056325432814 ≤ exp (-(kk 0 * 1)) ∧ exp (-(kk 0 * 1)) ≤ 0.87055056334138381 := by
  rw [kk_0, show log 2 / 5 * 1 = log 2 * (1 / 5) by ring]
  refine ⟨exp_neg_lower (1 / 5) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.87055056325432814 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (1 / 5) (by norm_num) 1 (by norm_num) 10 0.87055056334138381 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_0_3 : 0.65975395529029125 ≤ exp (-(kk 0 * 3)) ∧ exp (-(kk 0 * 3)) ≤ 0.65975395550864239 := by
  rw [kk_0, show log 2 / 5 * 3 = log 2 * (3 / 5) by ring]
  refine ⟨exp_neg_lower (3 / 5) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.65975395529029125 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / 5) (by norm_num) 1 (by norm_num) 10 0.65975395550864239 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_0_4 : 0.57434917738816954 ≤ exp (-(kk 0 * 4)) ∧ exp (-(kk 0 * 4)) ≤ 0.57434917761861762 := by
  rw [kk_0, show log 2 / 5 * 4 = log 2 * (4 / 5) by ring]
  refine ⟨exp_neg_lower (4 / 5) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.57434917738816954 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (4 / 5) (by norm_num) 2 (by norm_num) 10 0.57434917761861762 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_0_9 : 0.28717458862369592 ≤ exp (-(kk 0 * 9)) ∧ exp (-(kk 0 * 9)) ≤ 0.28717458890882447 := by
  rw [kk_0, show log 2 / 5 * 9 = log 2 * (9 / 5) by ring]
  refine ⟨exp_neg_lower (9 / 5) (by norm_num) 3 (by norm_num) 10 (by norm_num) 0.28717458862369592 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (9 / 5) (by norm_num) 3 (by norm_num) 10 0.28717458890882447 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_0_10 : 0.24999999987671751 ≤ exp (-(kk 0 * 10)) ∧ exp (-(kk 0 * 10)) ≤ 0.25000000019030129 := by
  rw [kk_0, show log 2 / 5 * 10 = log 2 * (10 / 5) by ring]
  refine ⟨exp_neg_lower (10 / 5) (by norm_num) 3 (by norm_num) 10 (by norm_num) 0.24999999987671751 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (10 / 5) (by norm_num) 3 (by norm_num) 10 0.25000000019030129 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_0_24 : 0.035896823550901189 ≤ exp (-(kk 0 * 24)) ∧ exp (-(kk 0 * 24)) ≤ 0.035896823664917969 := by
  rw [kk_0, show log 2 / 5 * 24 = log 2 * (24 / 5) by ring]
  refine ⟨exp_neg_lower (24 / 5) (by norm_num) 7 (by norm_num) 10 (by norm_num) 0.035896823550901189 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (24 / 5) (by norm_num) 7 (by norm_num) 10 0.035896823664917969 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_0_25 : 0.031249999960765990 ≤ exp (-(kk 0 * 25)) ∧ exp (-(kk 0 * 25)) ≤ 0.031250000074661947 := by
  rw [kk_0, show log 2 / 5 * 25 = log 2 * (25 / 5) by ring]
  refine ⟨exp_neg_lower (25 / 5) (by norm_num) 7 (by norm_num) 10 (by norm_num) 0.031249999960765990 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (25 / 5) (by norm_num) 7 (by norm_num) 10 0.031250000074661947 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_0_60 : 0.00024414062426714380 ≤ exp (-(kk 0 * 60)) ∧ exp (-(kk 0 * 60)) ≤ 0.00024414062633845114 := by
  rw [kk_0, show log 2 / 5 * 60 = log 2 * (60 / 5) by ring]
  refine ⟨exp_neg_lower (60 / 5) (by norm_num) 17 (by norm_num) 10 (by norm_num) 0.00024414062426714380 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (60 / 5) (by norm_num) 17 (by norm_num) 10 0.00024414062633845114 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma X_Pb_0 : 2.3990619707009045 ≤ Pb 0 ∧ Pb 0 ≤ 2.3990619707043409 := by
  have hE := E_0_60
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold Pb
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_3_0 : 2.0766465299331093 ≤ S9 0 3 ∧ S9 0 3 ≤ 2.0766465301422851 := by
  have hE := E_0_3
  have hP := X_Pb_0
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S9_4_0 : 1.9957173919192311 ≤ S9 0 4 ∧ S9 0 4 ≤ 1.9957173921395763 := by
  have hE := E_0_4
  have hP := X_Pb_0
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S6_9_0 : 1.4388222599115064 ≤ S6 0 9 ∧ S6 0 9 ≤ 1.4388222601975408 := by
  have hE := E_0_9
  have hP := X_S9_4_0
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S6_10_0 : 1.4097795978834932 ≤ S6 0 10 ∧ S6 0 10 ≤ 1.4097795981835671 := by
  have hE := E_0_10
  have hP := X_S9_4_0
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S3_24_0 : 0.99298564904505545 ≤ S3 0 24 ∧ S3 0 24 ≤ 0.99298564910511805 := by
  have hE := E_0_24
  have hP := X_S6_10_0
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S3_25_0 : 0.99097676866689780 ≤ S3 0 25 ∧ S3 0 25 ≤ 0.99097676872551378 := by
  have hE := E_0_25
  have hP := X_S6_10_0
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D12_0 : 2.3070758519893652 ≤ D12 0 ∧ D12 0 ≤ 2.3070758520542181 := by
  have hE := E_0_1
  have hP := X_Pb_0
  unfold D12
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D9_1_0 : 2.1963177680247309 ≤ D9 0 1 ∧ D9 0 1 ≤ 2.1963177681556743 := by
  have hE := E_0_1
  have hP := X_D12_0
  unfold D9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D6_9_0 : 1.4964295903973619 ≤ D6 0 9 ∧ D6 0 9 ≤ 1.4964295907149193 := by
  have hE := E_0_9
  have hP := X_D9_1_0
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D6_10_0 : 1.4599296918851377 ≤ D6 0 10 ∧ D6 0 10 ≤ 1.4599296922257661 := by
  have hE := E_0_10
  have hP := X_D9_1_0
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D3_24_0 : 0.99478587812049359 ≤ D3 0 24 ∧ D3 0 24 ≤ 0.99478587818772992 := by
  have hE := E_0_24
  have hP := X_D6_10_0
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D3_25_0 : 0.99254395910248160 ≤ D3 0 25 ∧ D3 0 25 ≤ 0.99254395916807680 := by
  have hE := E_0_25
  have hP := X_D6_10_0
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
