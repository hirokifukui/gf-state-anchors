import Marsh.P16Core

open Real

namespace Marsh.P16

lemma kk_7 : kk 7 = log 2 / 77 := by simp [kk, ht]
lemma E_7_1 : 0.99103848446150214 ≤ exp (-(kk 7 * 1)) ∧ exp (-(kk 7 * 1)) ≤ 0.99103848446793746 := by
  rw [kk_7, show log 2 / 77 * 1 = log 2 * (1 / 77) by ring]
  refine ⟨exp_neg_lower (1 / 77) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99103848446150214 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (1 / 77) (by norm_num) 1 (by norm_num) 10 0.99103848446793746 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_7_3 : 0.97335565997853933 ≤ exp (-(kk 7 * 3)) ∧ exp (-(kk 7 * 3)) ≤ 0.97335565999750082 := by
  rw [kk_7, show log 2 / 77 * 3 = log 2 * (3 / 77) by ring]
  refine ⟨exp_neg_lower (3 / 77) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.97335565997853933 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / 77) (by norm_num) 1 (by norm_num) 10 0.97335565999750082 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_7_4 : 0.96463291810715682 ≤ exp (-(kk 7 * 4)) ∧ exp (-(kk 7 * 4)) ≤ 0.96463291813221223 := by
  rw [kk_7, show log 2 / 77 * 4 = log 2 * (4 / 77) by ring]
  refine ⟨exp_neg_lower (4 / 77) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.96463291810715682 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (4 / 77) (by norm_num) 1 (by norm_num) 10 0.96463291813221223 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_7_9 : 0.92217782712850192 ≤ exp (-(kk 7 * 9)) ∧ exp (-(kk 7 * 9)) ≤ 0.92217782718239544 := by
  rw [kk_7, show log 2 / 77 * 9 = log 2 * (9 / 77) by ring]
  refine ⟨exp_neg_lower (9 / 77) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.92217782712850192 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (9 / 77) (by norm_num) 1 (by norm_num) 10 0.92217782718239544 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_7_10 : 0.91391371620143166 ≤ exp (-(kk 7 * 10)) ∧ exp (-(kk 7 * 10)) ≤ 0.91391371626077672 := by
  rw [kk_7, show log 2 / 77 * 10 = log 2 * (10 / 77) by ring]
  refine ⟨exp_neg_lower (10 / 77) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.91391371620143166 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (10 / 77) (by norm_num) 1 (by norm_num) 10 0.91391371626077672 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_7_24 : 0.80569833998892875 ≤ exp (-(kk 7 * 24)) ∧ exp (-(kk 7 * 24)) ≤ 0.80569834011453573 := by
  rw [kk_7, show log 2 / 77 * 24 = log 2 * (24 / 77) by ring]
  refine ⟨exp_neg_lower (24 / 77) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.80569833998892875 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (24 / 77) (by norm_num) 1 (by norm_num) 10 0.80569834011453573 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_7_25 : 0.79847806179577455 ≤ exp (-(kk 7 * 25)) ∧ exp (-(kk 7 * 25)) ≤ 0.79847806192546202 := by
  rw [kk_7, show log 2 / 77 * 25 = log 2 * (25 / 77) by ring]
  refine ⟨exp_neg_lower (25 / 77) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.79847806179577455 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (25 / 77) (by norm_num) 1 (by norm_num) 10 0.79847806192546202 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_7_60 : 0.58268142294339245 ≤ exp (-(kk 7 * 60)) ∧ exp (-(kk 7 * 60)) ≤ 0.58268142317096757 := by
  rw [kk_7, show log 2 / 77 * 60 = log 2 * (60 / 77) by ring]
  refine ⟨exp_neg_lower (60 / 77) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.58268142294339245 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (60 / 77) (by norm_num) 2 (by norm_num) 10 0.58268142317096757 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma X_Pb_7 : 1.4327985189593648 ≤ Pb 7 ∧ Pb 7 ≤ 1.4327985193369120 := by
  have hE := E_7_60
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold Pb
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_3_7 : 1.4332959283155416 ≤ S9 7 3 ∧ S9 7 3 ≤ 1.4332959286833834 := by
  have hE := E_7_3
  have hP := X_Pb_7
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_4_7 : 1.4334587686566761 ≤ S9 7 4 ∧ S9 7 4 ≤ 1.4334587690213384 := by
  have hE := E_7_4
  have hP := X_Pb_7
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S6_9_7 : 1.4164163533788411 ≤ S6 7 9 ∧ S6 7 9 ≤ 1.4164163537269269 := by
  have hE := E_7_9
  have hP := X_S9_4_7
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S6_10_7 : 1.4146065811105470 ≤ S6 7 10 ∧ S6 7 10 ≤ 1.4146065814568131 := by
  have hE := E_7_10
  have hP := X_S9_4_7
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S3_24_7 : 1.3296696348442233 ≤ S3 7 24 ∧ S3 7 24 ≤ 1.3296696351781172 := by
  have hE := E_7_24
  have hP := X_S6_10_7
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S3_25_7 : 1.3265133654593663 ≤ S3 7 25 ∧ S3 7 25 ≤ 1.3265133657925438 := by
  have hE := E_7_25
  have hP := X_S6_10_7
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D12_7 : 1.4350896960232692 ≤ D12 7 ∧ D12 7 ≤ 1.4350896963990785 := by
  have hE := E_7_1
  have hP := X_Pb_7
  unfold D12
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D9_1_7 : 1.4352364614872299 ≤ D9 7 1 ∧ D9 7 1 ≤ 1.4352364618597769 := by
  have hE := E_7_1
  have hP := X_D12_7
  unfold D9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D6_9_7 : 1.4180557022906231 ≤ D6 7 9 ∧ D6 7 9 ≤ 1.4180557026460758 := by
  have hE := E_7_9
  have hP := X_D9_1_7
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D6_10_7 : 1.4162312389715831 ≤ D6 7 10 ∧ D6 7 10 ≤ 1.4162312393251606 := by
  have hE := E_7_10
  have hP := X_D9_1_7
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D3_24_7 : 1.3309786189859101 ≤ D3 7 24 ∧ D3 7 24 ≤ 1.3309786193258988 := by
  have hE := E_7_24
  have hP := X_D6_10_7
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D3_25_7 : 1.3278106191193277 ≤ D3 7 25 ∧ D3 7 25 ≤ 1.3278106194585539 := by
  have hE := E_7_25
  have hP := X_D6_10_7
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
