import Marsh.P16Core

open Real

namespace Marsh.P16

lemma kk_11 : kk 11 = log 2 / 239 := by simp [kk, ht]
lemma E_11_1 : 0.99710400410058376 ≤ exp (-(kk 11 * 1)) ∧ exp (-(kk 11 * 1)) ≤ 0.99710400410266976 := by
  rw [kk_11, show log 2 / 239 * 1 = log 2 * (1 / 239) by ring]
  refine ⟨exp_neg_lower (1 / 239) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99710400410058376 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (1 / 239) (by norm_num) 1 (by norm_num) 10 0.99710400410266976 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_11_3 : 0.99133714839038362 ≤ exp (-(kk 11 * 3)) ∧ exp (-(kk 11 * 3)) ≤ 0.99133714839660541 := by
  rw [kk_11, show log 2 / 239 * 3 = log 2 * (3 / 239) by ring]
  refine ⟨exp_neg_lower (3 / 239) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99133714839038362 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / 239) (by norm_num) 1 (by norm_num) 10 0.99133714839660541 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_11_4 : 0.98846624007370608 ≤ exp (-(kk 11 * 4)) ∧ exp (-(kk 11 * 4)) ≤ 0.98846624008197778 := by
  rw [kk_11, show log 2 / 239 * 4 = log 2 * (4 / 239) by ring]
  refine ⟨exp_neg_lower (4 / 239) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98846624007370608 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (4 / 239) (by norm_num) 1 (by norm_num) 10 0.98846624008197778 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_11_9 : 0.97423593006149977 ≤ exp (-(kk 11 * 9)) ∧ exp (-(kk 11 * 9)) ≤ 0.97423593007984313 := by
  rw [kk_11, show log 2 / 239 * 9 = log 2 * (9 / 239) by ring]
  refine ⟨exp_neg_lower (9 / 239) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.97423593006149977 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (9 / 239) (by norm_num) 1 (by norm_num) 10 0.97423593007984313 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_11_10 : 0.97141454680297770 ≤ exp (-(kk 11 * 10)) ∧ exp (-(kk 11 * 10)) ≤ 0.97141454682330019 := by
  rw [kk_11, show log 2 / 239 * 10 = log 2 * (10 / 239) by ring]
  refine ⟨exp_neg_lower (10 / 239) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.97141454680297770 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (10 / 239) (by norm_num) 1 (by norm_num) 10 0.97141454682330019 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_11_24 : 0.93276243276352607 ≤ exp (-(kk 11 * 24)) ∧ exp (-(kk 11 * 24)) ≤ 0.93276243281035934 := by
  rw [kk_11, show log 2 / 239 * 24 = log 2 * (24 / 239) by ring]
  refine ⟨exp_neg_lower (24 / 239) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.93276243276352607 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (24 / 239) (by norm_num) 1 (by norm_num) 10 0.93276243281035934 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_11_25 : 0.93006115658311338 ≤ exp (-(kk 11 * 25)) ∧ exp (-(kk 11 * 25)) ≤ 0.93006115663175676 := by
  rw [kk_11, show log 2 / 239 * 25 = log 2 * (25 / 239) by ring]
  refine ⟨exp_neg_lower (25 / 239) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.93006115658311338 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (25 / 239) (by norm_num) 1 (by norm_num) 10 0.93006115663175676 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_11_60 : 0.84028694477682195 ≤ exp (-(kk 11 * 60)) ∧ exp (-(kk 11 * 60)) ≤ 0.84028694488230276 := by
  rw [kk_11, show log 2 / 239 * 60 = log 2 * (60 / 239) by ring]
  refine ⟨exp_neg_lower (60 / 239) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.84028694477682195 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (60 / 239) (by norm_num) 1 (by norm_num) 10 0.84028694488230276 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma X_Pb_11 : 1.0054309584402597 ≤ Pb 11 ∧ Pb 11 ≤ 1.0054309586152524 := by
  have hE := E_11_60
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold Pb
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_3_11 : 1.0092949024780572 ≤ S9 11 3 ∧ S9 11 3 ≤ 1.0092949026543092 := by
  have hE := E_11_3
  have hP := X_Pb_11
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_4_11 : 1.0105754310583947 ≤ S9 11 4 ∧ S9 11 4 ≤ 1.0105754312350586 := by
  have hE := E_11_4
  have hP := X_Pb_11
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S6_9_11 : 1.0158285076967367 ≤ S6 11 9 ∧ S6 11 9 ≤ 1.0158285078725891 := by
  have hE := E_11_9
  have hP := X_S9_4_11
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S6_10_11 : 1.0164037639554988 ≤ S6 11 10 ∧ S6 11 10 ≤ 1.0164037641312563 := by
  have hE := E_11_10
  have hP := X_S9_4_11
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S3_24_11 : 1.0137857506710702 ≤ S3 11 24 ∧ S3 11 24 ≤ 1.0137857508368338 := by
  have hE := E_11_24
  have hP := X_S6_10_11
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S3_25_11 : 1.0136805717180548 ≤ S3 11 25 ∧ S3 11 25 ≤ 1.0136805718834142 := by
  have hE := E_11_25
  have hP := X_S6_10_11
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D12_11 : 1.0074090280143453 ≤ D12 11 ∧ D12 11 ≤ 1.0074090281902562 := by
  have hE := E_11_1
  have hP := X_Pb_11
  unfold D12
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D9_1_11 : 1.0086950180793925 ≤ D9 11 1 ∧ D9 11 1 ≤ 1.0086950182557204 := by
  have hE := E_11_1
  have hP := X_D12_11
  unfold D9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D6_9_11 : 1.0139965418092042 ≤ D6 11 9 ∧ D6 11 9 ≤ 1.0139965419847639 := by
  have hE := E_11_9
  have hP := X_D9_1_11
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D6_10_11 : 1.0145771034336607 ≤ D6 11 10 ∧ D6 11 10 ≤ 1.0145771036091301 := by
  have hE := E_11_10
  have hP := X_D9_1_11
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D3_24_11 : 1.0120819103588874 ≤ D3 11 24 ∧ D3 11 24 ≤ 1.0120819105242967 := by
  have hE := E_11_24
  have hP := X_D6_10_11
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D3_25_11 : 1.0119816657204294 ≤ D3 11 25 ∧ D3 11 25 ≤ 1.0119816658854319 := by
  have hE := E_11_25
  have hP := X_D6_10_11
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
