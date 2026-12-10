import Marsh.P16Core

open Real

namespace Marsh.P16

lemma kk_13 : kk 13 = log 2 / 390 := by simp [kk, ht]
lemma E_13_1 : 0.99822427799960625 ≤ exp (-(kk 13 * 1)) ∧ exp (-(kk 13 * 1)) ≤ 0.99822427800088603 := by
  rw [kk_13, show log 2 / 390 * 1 = log 2 * (1 / 390) by ring]
  refine ⟨exp_neg_lower (1 / 390) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99822427799960625 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (1 / 390) (by norm_num) 1 (by norm_num) 10 0.99822427800088603 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_13_3 : 0.99468228796550039 ≤ exp (-(kk 13 * 3)) ∧ exp (-(kk 13 * 3)) ≤ 0.99468228796932610 := by
  rw [kk_13, show log 2 / 390 * 3 = log 2 * (3 / 390) by ring]
  refine ⟨exp_neg_lower (3 / 390) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99468228796550039 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / 390) (by norm_num) 1 (by norm_num) 10 0.99468228796932610 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_13_4 : 0.99291600874335807 ≤ exp (-(kk 13 * 4)) ∧ exp (-(kk 13 * 4)) ≤ 0.99291600874844995 := by
  rw [kk_13, show log 2 / 390 * 4 = log 2 * (4 / 390) by ring]
  refine ⟨exp_neg_lower (4 / 390) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99291600874335807 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (4 / 390) (by norm_num) 1 (by norm_num) 10 0.99291600874844995 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_13_9 : 0.98413154770575998 ≤ exp (-(kk 13 * 9)) ∧ exp (-(kk 13 * 9)) ≤ 0.98413154771711536 := by
  rw [kk_13, show log 2 / 390 * 9 = log 2 * (9 / 390) by ring]
  refine ⟨exp_neg_lower (9 / 390) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98413154770575998 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (9 / 390) (by norm_num) 1 (by norm_num) 10 0.98413154771711536 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_13_10 : 0.98238400366521732 ≤ exp (-(kk 13 * 10)) ∧ exp (-(kk 13 * 10)) ≤ 0.98238400367781199 := by
  rw [kk_13, show log 2 / 390 * 10 = log 2 * (10 / 390) by ring]
  refine ⟨exp_neg_lower (10 / 390) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98238400366521732 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (10 / 390) (by norm_num) 1 (by norm_num) 10 0.98238400367781199 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_13_24 : 0.95824172420095080 ≤ exp (-(kk 13 * 24)) ∧ exp (-(kk 13 * 24)) ≤ 0.95824172423043517 := by
  rw [kk_13, show log 2 / 390 * 24 = log 2 * (24 / 390) by ring]
  refine ⟨exp_neg_lower (24 / 390) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.95824172420095080 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (24 / 390) (by norm_num) 1 (by norm_num) 10 0.95824172423043517 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_13_25 : 0.95654015328959193 ≤ exp (-(kk 13 * 25)) ∧ exp (-(kk 13 * 25)) ≤ 0.95654015332025028 := by
  rw [kk_13, show log 2 / 390 * 25 = log 2 * (25 / 390) by ring]
  refine ⟨exp_neg_lower (25 / 390) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.95654015328959193 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (25 / 390) (by norm_num) 1 (by norm_num) 10 0.95654015332025028 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_13_60 : 0.89885097316234596 ≤ exp (-(kk 13 * 60)) ∧ exp (-(kk 13 * 60)) ≤ 0.89885097323148840 := by
  rw [kk_13, show log 2 / 390 * 60 = log 2 * (60 / 390) by ring]
  refine ⟨exp_neg_lower (60 / 390) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.89885097316234596 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (60 / 390) (by norm_num) 1 (by norm_num) 10 0.89885097323148840 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma X_Pb_13 : 0.90827323540896074 ≤ Pb 13 ∧ Pb 13 ≤ 0.90827323552366806 := by
  have hE := E_13_60
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold Pb
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_3_13 : 0.91116178342591355 ≤ S9 13 3 ∧ S9 13 3 ≤ 0.91116178354208900 := by
  have hE := E_13_3
  have hP := X_Pb_13
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_4_13 : 0.91212121528522019 ≤ S9 13 4 ∧ S9 13 4 ≤ 0.91212121540188082 := by
  have hE := E_13_4
  have hP := X_Pb_13
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S6_9_13 : 0.91691897494289798 ≤ S6 13 9 ∧ S6 13 9 ≤ 0.91691897506114065 := by
  have hE := E_13_9
  have hP := X_S9_4_13
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S6_10_13 : 0.91744733751678479 ≤ S6 13 10 ∧ S6 13 10 ≤ 0.91744733763519829 := by
  have hE := E_13_10
  have hP := X_S9_4_13
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S3_24_13 : 0.91995365513435509 ≤ S3 13 24 ∧ S3 13 24 ≤ 0.91995365524959350 := by
  have hE := E_13_24
  have hP := X_S6_10_13
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S3_25_13 : 0.92005578284607564 ≤ S3 13 25 ∧ S3 13 25 ≤ 0.92005578296118303 := by
  have hE := E_13_25
  have hP := X_S6_10_13
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D12_13 : 0.90965864264031659 ≤ D12 13 ∧ D12 13 ≤ 0.90965864275581871 := by
  have hE := E_13_1
  have hP := X_Pb_13
  unfold D12
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D9_1_13 : 0.91062074365978398 ≤ D9 13 1 ∧ D9 13 1 ≤ 0.91062074377577440 := by
  have hE := E_13_1
  have hP := X_D12_13
  unfold D9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D6_9_13 : 0.91544231347985183 ≤ D6 13 9 ∧ D6 13 9 ≤ 0.91544231359745196 := by
  have hE := E_13_9
  have hP := X_D9_1_13
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D6_10_13 : 0.91597329819398382 ≤ D6 13 10 ∧ D6 13 10 ≤ 0.91597329831175780 := by
  have hE := E_13_10
  have hP := X_D9_1_13
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D3_24_13 : 0.91854116915209083 ≤ D3 13 24 ∧ D3 13 24 ≤ 0.91854116926675988 := by
  have hE := E_13_24
  have hP := X_D6_10_13
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D3_25_13 : 0.91864580504624353 ≤ D3 13 25 ∧ D3 13 25 ≤ 0.91864580516078437 := by
  have hE := E_13_25
  have hP := X_D6_10_13
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
end Marsh.P16
