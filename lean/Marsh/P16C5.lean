import Marsh.P16Core

open Real

namespace Marsh.P16

lemma kk_5 : kk 5 = log 2 / (383/10) := by simp [kk, ht]
lemma E_5_1 : 0.98206494476218510 ≤ exp (-(kk 5 * 1)) ∧ exp (-(kk 5 * 1)) ≤ 0.98206494477500580 := by
  rw [kk_5, show log 2 / (383/10) * 1 = log 2 * (1 / (383/10)) by ring]
  refine ⟨exp_neg_lower (1 / (383/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98206494476218510 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (1 / (383/10)) (by norm_num) 1 (by norm_num) 10 0.98206494477500580 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_5_3 : 0.94715406380452610 ≤ exp (-(kk 5 * 3)) ∧ exp (-(kk 5 * 3)) ≤ 0.94715406384162092 := by
  rw [kk_5, show log 2 / (383/10) * 3 = log 2 * (3 / (383/10)) by ring]
  refine ⟨exp_neg_lower (3 / (383/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.94715406380452610 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / (383/10)) (by norm_num) 1 (by norm_num) 10 0.94715406384162092 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_5_4 : 0.93016680335147107 ≤ exp (-(kk 5 * 4)) ∧ exp (-(kk 5 * 4)) ≤ 0.93016680340004376 := by
  rw [kk_5, show log 2 / (383/10) * 4 = log 2 * (4 / (383/10)) by ring]
  refine ⟨exp_neg_lower (4 / (383/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.93016680335147107 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (4 / (383/10)) (by norm_num) 1 (by norm_num) 10 0.93016680340004376 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_5_9 : 0.84969268785607464 ≤ exp (-(kk 5 * 9)) ∧ exp (-(kk 5 * 9)) ≤ 0.84969268795591088 := by
  rw [kk_5, show log 2 / (383/10) * 9 = log 2 * (9 / (383/10)) by ring]
  refine ⟨exp_neg_lower (9 / (383/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.84969268785607464 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (9 / (383/10)) (by norm_num) 1 (by norm_num) 10 0.84969268795591088 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_5_10 : 0.83445340256420815 ≤ exp (-(kk 5 * 10)) ∧ exp (-(kk 5 * 10)) ≤ 0.83445340267315259 := by
  rw [kk_5, show log 2 / (383/10) * 10 = log 2 * (10 / (383/10)) by ring]
  refine ⟨exp_neg_lower (10 / (383/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.83445340256420815 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (10 / (383/10)) (by norm_num) 1 (by norm_num) 10 0.83445340267315259 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_5_24 : 0.64768675463129589 ≤ exp (-(kk 5 * 24)) ∧ exp (-(kk 5 * 24)) ≤ 0.64768675486461705 := by
  rw [kk_5, show log 2 / (383/10) * 24 = log 2 * (24 / (383/10)) by ring]
  refine ⟨exp_neg_lower (24 / (383/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.64768675463129589 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (24 / (383/10)) (by norm_num) 1 (by norm_num) 10 0.64768675486461705 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_5_25 : 0.63607045690948931 ≤ exp (-(kk 5 * 25)) ∧ exp (-(kk 5 * 25)) ≤ 0.63607045716117076 := by
  rw [kk_5, show log 2 / (383/10) * 25 = log 2 * (25 / (383/10)) by ring]
  refine ⟨exp_neg_lower (25 / (383/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.63607045690948931 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (25 / (383/10)) (by norm_num) 1 (by norm_num) 10 0.63607045716117076 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_5_60 : 0.33760785237392115 ≤ exp (-(kk 5 * 60)) ∧ exp (-(kk 5 * 60)) ≤ 0.33760785264661749 := by
  rw [kk_5, show log 2 / (383/10) * 60 = log 2 * (60 / (383/10)) by ring]
  refine ⟨exp_neg_lower (60 / (383/10)) (by norm_num) 3 (by norm_num) 10 (by norm_num) 0.33760785237392115 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (60 / (383/10)) (by norm_num) 3 (by norm_num) 10 0.33760785264661749 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma X_Pb_5 : 1.8393755724592615 ≤ Pb 5 ∧ Pb 5 ≤ 1.8393755729116649 := by
  have hE := E_5_60
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold Pb
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_3_5 : 1.8188761807894020 ≤ S9 5 3 ∧ S9 5 3 ≤ 1.8188761812322872 := by
  have hE := E_5_3
  have hP := X_Pb_5
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S9_4_5 : 1.8122866768370637 ≤ S9 5 4 ∧ S9 5 4 ≤ 1.8122866772767162 := by
  have hE := E_5_4
  have hP := X_Pb_5
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S6_9_5 : 1.7224300080649345 ≤ S6 5 9 ∧ S6 5 9 ≤ 1.7224300084981882 := by
  have hE := E_5_9
  have hP := X_S9_4_5
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S6_10_5 : 1.7133196634565231 ≤ S6 5 10 ∧ S6 5 10 ≤ 1.7133196638885218 := by
  have hE := E_5_10
  have hP := X_S9_4_5
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S3_24_5 : 1.4540690234809506 ≤ S3 5 24 ∧ S3 5 24 ≤ 1.4540690239324405 := by
  have hE := E_5_24
  have hP := X_S6_10_5
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S3_25_5 : 1.4455211398628553 ≤ S3 5 25 ∧ S3 5 25 ≤ 1.4455211403228374 := by
  have hE := E_5_25
  have hP := X_S6_10_5
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D12_5 : 1.8366690188763448 ≤ D12 5 ∧ D12 5 ≤ 1.8366690193225692 := by
  have hE := E_5_1
  have hP := X_Pb_5
  unfold D12
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D9_1_5 : 1.8297603993900797 ≤ D9 5 1 ∧ D9 5 1 ≤ 1.8297603998332397 := by
  have hE := E_5_1
  have hP := X_D12_5
  unfold D9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D6_9_5 : 1.7372773023478580 ≤ D6 5 9 ∧ D6 5 9 ≤ 1.7372773027858365 := by
  have hE := E_5_9
  have hP := X_D9_1_5
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D6_10_5 : 1.7279006706963502 ≤ D6 5 10 ∧ D6 5 10 ≤ 1.7279006711331795 := by
  have hE := E_5_10
  have hP := X_D9_1_5
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D3_24_5 : 1.4635129487393696 ≤ D3 5 24 ∧ D3 5 24 ≤ 1.4635129491973903 := by
  have hE := E_5_24
  have hP := X_D6_10_5
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D3_25_5 : 1.4547956878000927 ≤ D3 5 25 ∧ D3 5 25 ≤ 1.4547956882668172 := by
  have hE := E_5_25
  have hP := X_D6_10_5
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
