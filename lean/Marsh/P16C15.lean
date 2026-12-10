import Marsh.P16Core

open Real

namespace Marsh.P16

lemma kk_15 : kk 15 = log 2 / 635 := by simp [kk, ht]
lemma E_15_1 : 0.99890902518275138 ≤ exp (-(kk 15 * 1)) ∧ exp (-(kk 15 * 1)) ≤ 0.99890902518353793 := by
  rw [kk_15, show log 2 / 635 * 1 = log 2 * (1 / 635) by ring]
  refine ⟨exp_neg_lower (1 / 635) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99890902518275138 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (1 / 635) (by norm_num) 1 (by norm_num) 10 0.99890902518353793 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_15_3 : 0.99673064492790312 ≤ exp (-(kk 15 * 3)) ∧ exp (-(kk 15 * 3)) ≤ 0.99673064493025761 := by
  rw [kk_15, show log 2 / 635 * 3 = log 2 * (3 / 635) by ring]
  refine ⟨exp_neg_lower (3 / 635) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99673064492790312 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / 635) (by norm_num) 1 (by norm_num) 10 0.99673064493025761 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_15_4 : 0.99564323689470681 ≤ exp (-(kk 15 * 4)) ∧ exp (-(kk 15 * 4)) ≤ 0.99564323689784270 := by
  rw [kk_15, show log 2 / 635 * 4 = log 2 * (4 / 635) by ring]
  refine ⟨exp_neg_lower (4 / 635) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99564323689470681 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (4 / 635) (by norm_num) 1 (by norm_num) 10 0.99564323689784270 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_15_9 : 0.99022396588637307 ≤ exp (-(kk 15 * 9)) ∧ exp (-(kk 15 * 9)) ≤ 0.99022396589339042 := by
  rw [kk_15, show log 2 / 635 * 9 = log 2 * (9 / 635) by ring]
  refine ⟨exp_neg_lower (9 / 635) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99022396588637307 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (9 / 635) (by norm_num) 1 (by norm_num) 10 0.99022396589339042 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_15_10 : 0.98914365647615499 ≤ exp (-(kk 15 * 10)) ∧ exp (-(kk 15 * 10)) ≤ 0.98914365648394353 := by
  rw [kk_15, show log 2 / 635 * 10 = log 2 * (10 / 635) by ring]
  refine ⟨exp_neg_lower (10 / 635) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98914365647615499 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (10 / 635) (by norm_num) 1 (by norm_num) 10 0.98914365648394353 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_15_24 : 0.97414249358662280 ≤ exp (-(kk 15 * 24)) ∧ exp (-(kk 15 * 24)) ≤ 0.97414249360503180 := by
  rw [kk_15, show log 2 / 635 * 24 = log 2 * (24 / 635) by ring]
  refine ⟨exp_neg_lower (24 / 635) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.97414249358662280 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (24 / 635) (by norm_num) 1 (by norm_num) 10 0.97414249360503180 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_15_25 : 0.97307972865770802 ≤ exp (-(kk 15 * 25)) ∧ exp (-(kk 15 * 25)) ≤ 0.97307972867686314 := by
  rw [kk_15, show log 2 / 635 * 25 = log 2 * (25 / 635) by ring]
  refine ⟨exp_neg_lower (25 / 635) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.97307972865770802 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (25 / 635) (by norm_num) 1 (by norm_num) 10 0.97307972867686314 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_15_60 : 0.93660445862450042 ≤ exp (-(kk 15 * 60)) ∧ exp (-(kk 15 * 60)) ≤ 0.93660445866874946 := by
  rw [kk_15, show log 2 / 635 * 60 = log 2 * (60 / 635) by ring]
  refine ⟨exp_neg_lower (60 / 635) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.93660445862450042 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (60 / 635) (by norm_num) 1 (by norm_num) 10 0.93660445866874946 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma X_Pb_15 : 0.84564020306854464 ≤ Pb 15 ∧ Pb 15 ≤ 0.84564020314195381 := by
  have hE := E_15_60
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold Pb
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_3_15 : 0.84762086597847828 ≤ S9 15 3 ∧ S9 15 3 ≤ 0.84762086605307387 := by
  have hE := E_15_3
  have hP := X_Pb_15
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_4_15 : 0.84827964690371374 ≤ S9 15 4 ∧ S9 15 4 ≤ 0.84827964697870290 := by
  have hE := E_15_4
  have hP := X_Pb_15
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S6_9_15 : 0.85185950695699211 ≤ S6 15 9 ∧ S6 15 9 ≤ 0.85185950703381785 := by
  have hE := E_15_9
  have hP := X_S9_4_15
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S6_10_15 : 0.85225510260016248 ≤ S6 15 10 ∧ S6 15 10 ≤ 0.85225510267718961 := by
  have hE := E_15_10
  have hP := X_S9_4_15
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S3_24_15 : 0.85549277003790488 ≤ S3 15 24 ∧ S3 15 24 ≤ 0.85549277011524531 := by
  have hE := E_15_24
  have hP := X_S6_10_15
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S3_25_15 : 0.85562584085105088 ≤ S3 15 25 ∧ S3 15 25 ≤ 0.85562584092840287 := by
  have hE := E_15_25
  have hP := X_S6_10_15
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D12_15 : 0.84655970587863624 ≤ D12 15 ∧ D12 15 ≤ 0.84655970595262826 := by
  have hE := E_15_1
  have hP := X_Pb_15
  unfold D12
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D9_1_15 : 0.84721964450281686 ≤ D9 15 1 ∧ D9 15 1 ≤ 0.84721964457720395 := by
  have hE := E_15_1
  have hP := X_D12_15
  unfold D9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D6_9_15 : 0.85080986717571949 ≤ D6 15 9 ∧ D6 15 9 ≤ 0.85080986725195648 := by
  have hE := E_15_9
  have hP := X_D9_1_15
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D6_10_15 : 0.85120660794945758 ≤ D6 15 10 ∧ D6 15 10 ≤ 0.85120660802589743 := by
  have hE := E_15_10
  have hP := X_D9_1_15
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D3_24_15 : 0.85447138684433567 ≤ D3 15 24 ∧ D3 15 24 ≤ 0.85447138692112331 := by
  have hE := E_15_24
  have hP := X_D6_10_15
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D3_25_15 : 0.85460557196082381 ≤ D3 15 25 ∧ D3 15 25 ≤ 0.85460557203762442 := by
  have hE := E_15_25
  have hP := X_D6_10_15
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
end Marsh.P16
