import Marsh.P16Core

open Real

namespace Marsh.P16

lemma kk_12 : kk 12 = log 2 / 305 := by simp [kk, ht]
lemma E_12_1 : 0.99772996672384613 ≤ exp (-(kk 12 * 1)) ∧ exp (-(kk 12 * 1)) ≤ 0.99772996672548177 := by
  rw [kk_12, show log 2 / 305 * 1 = log 2 * (1 / 305) by ring]
  refine ⟨exp_neg_lower (1 / 305) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99772996672384613 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (1 / 305) (by norm_num) 1 (by norm_num) 10 0.99772996672548177 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_12_3 : 0.99320534762716554 ≤ exp (-(kk 12 * 3)) ∧ exp (-(kk 12 * 3)) ≤ 0.99320534763205016 := by
  rw [kk_12, show log 2 / 305 * 3 = log 2 * (3 / 305) by ring]
  refine ⟨exp_neg_lower (3 / 305) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99320534762716554 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / 305) (by norm_num) 1 (by norm_num) 10 0.99320534763205016 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_12_4 : 0.99095073843799791 ≤ exp (-(kk 12 * 4)) ∧ exp (-(kk 12 * 4)) ≤ 0.99095073844449596 := by
  rw [kk_12, show log 2 / 305 * 4 = log 2 * (4 / 305) by ring]
  refine ⟨exp_neg_lower (4 / 305) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99095073843799791 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (4 / 305) (by norm_num) 1 (by norm_num) 10 0.99095073844449596 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_12_9 : 0.97975423109333923 ≤ exp (-(kk 12 * 9)) ∧ exp (-(kk 12 * 9)) ≤ 0.97975423110779463 := by
  rw [kk_12, show log 2 / 305 * 9 = log 2 * (9 / 305) by ring]
  refine ⟨exp_neg_lower (9 / 305) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.97975423109333923 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (9 / 305) (by norm_num) 1 (by norm_num) 10 0.97975423110779463 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_12_10 : 0.97753015638630481 ≤ exp (-(kk 12 * 10)) ∧ exp (-(kk 12 * 10)) ≤ 0.97753015640232990 := by
  rw [kk_12, show log 2 / 305 * 10 = log 2 * (10 / 305) by ring]
  refine ⟨exp_neg_lower (10 / 305) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.97753015638630481 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (10 / 305) (by norm_num) 1 (by norm_num) 10 0.97753015640232990 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_12_24 : 0.94691804715015768 ≤ exp (-(kk 12 * 24)) ∧ exp (-(kk 12 * 24)) ≤ 0.94691804718741348 := by
  rw [kk_12, show log 2 / 305 * 24 = log 2 * (24 / 305) by ring]
  refine ⟨exp_neg_lower (24 / 305) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.94691804715015768 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (24 / 305) (by norm_num) 1 (by norm_num) 10 0.94691804718741348 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_12_25 : 0.94476851167333619 ≤ exp (-(kk 12 * 25)) ∧ exp (-(kk 12 * 25)) ≤ 0.94476851171205622 := by
  rw [kk_12, show log 2 / 305 * 25 = log 2 * (25 / 305) by ring]
  refine ⟨exp_neg_lower (25 / 305) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.94476851167333619 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (25 / 305) (by norm_num) 1 (by norm_num) 10 0.94476851171205622 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_12_60 : 0.87253123819952480 ≤ exp (-(kk 12 * 60)) ∧ exp (-(kk 12 * 60)) ≤ 0.87253123828534806 := by
  rw [kk_12, show log 2 / 305 * 60 = log 2 * (60 / 305) by ring]
  refine ⟨exp_neg_lower (60 / 305) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.87253123819952480 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (60 / 305) (by norm_num) 1 (by norm_num) 10 0.87253123828534806 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma X_Pb_12 : 0.95193767568460756 ≤ Pb 12 ∧ Pb 12 ≤ 0.95193767582698836 := by
  have hE := E_12_60
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold Pb
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_3_12 : 0.95533180379092752 ≤ S9 12 3 ∧ S9 12 3 ≤ 0.95533180393478091 := by
  have hE := E_12_3
  have hP := X_Pb_12
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_4_12 : 0.95645804719498175 ≤ S9 12 4 ∧ S9 12 4 ≤ 0.95645804733932008 := by
  have hE := E_12_4
  have hP := X_Pb_12
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S6_9_12 : 0.96168163682559207 ≤ S6 12 9 ∧ S6 12 9 ≤ 0.96168163697073779 := by
  have hE := E_12_9
  have hP := X_S9_4_12
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S6_10_12 : 0.96225546801130915 ≤ S6 12 10 ∧ S6 12 10 ≤ 0.96225546815653885 := by
  have hE := E_12_10
  have hP := X_S9_4_12
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S3_24_12 : 0.96306292583453998 ≤ S3 12 24 ∧ S3 12 24 ≤ 0.96306292597262733 := by
  have hE := E_12_24
  have hP := X_S6_10_12
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S3_25_12 : 0.96309562356218421 ≤ S3 12 25 ∧ S3 12 25 ≤ 0.96309562369998165 := by
  have hE := E_12_25
  have hP := X_S6_10_12
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D12_12 : 0.95360962175846192 ≤ D12 12 ∧ D12 12 ≤ 0.95360962190172422 := by
  have hE := E_12_1
  have hP := X_Pb_12
  unfold D12
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D9_1_12 : 0.95473977457303461 ≤ D9 12 1 ∧ D9 12 1 ≤ 0.95473977471678603 := by
  have hE := E_12_1
  have hP := X_D12_12
  unfold D9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D6_9_12 : 0.95999815195404267 ≤ D6 12 9 ∧ D6 12 9 ≤ 0.95999815209863821 := by
  have hE := E_12_9
  have hP := X_D9_1_12
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D6_10_12 : 0.96057580470643532 ≤ D6 12 10 ∧ D6 12 10 ≤ 0.96057580485111883 := by
  have hE := E_12_10
  have hP := X_D9_1_12
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D3_24_12 : 0.96147242233795650 ≤ D3 12 24 ∧ D3 12 24 ≤ 0.96147242247558923 := by
  have hE := E_12_24
  have hP := X_D6_10_12
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D3_25_12 : 0.96150873056146120 ≤ D3 12 25 ∧ D3 12 25 ≤ 0.96150873069880767 := by
  have hE := E_12_25
  have hP := X_D6_10_12
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
end Marsh.P16
