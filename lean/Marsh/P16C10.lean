import Marsh.P16Core

open Real

namespace Marsh.P16

lemma kk_10 : kk 10 = log 2 / 187 := by simp [kk, ht]
lemma E_10_1 : 0.99630019180299560 ≤ exp (-(kk 10 * 1)) ∧ exp (-(kk 10 * 1)) ≤ 0.99630019180565952 := by
  rw [kk_10, show log 2 / 187 * 1 = log 2 * (1 / 187) by ring]
  refine ⟨exp_neg_lower (1 / 187) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99630019180299560 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (1 / 187) (by norm_num) 1 (by norm_num) 10 0.99630019180565952 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_10_3 : 0.98894159050594762 ≤ exp (-(kk 10 * 3)) ∧ exp (-(kk 10 * 3)) ≤ 0.98894159051388032 := by
  rw [kk_10, show log 2 / 187 * 3 = log 2 * (3 / 187) by ring]
  refine ⟨exp_neg_lower (3 / 187) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98894159050594762 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / 187) (by norm_num) 1 (by norm_num) 10 0.98894159051388032 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_10_4 : 0.98528269630303515 ≤ exp (-(kk 10 * 4)) ∧ exp (-(kk 10 * 4)) ≤ 0.98528269631357295 := by
  rw [kk_10, show log 2 / 187 * 4 = log 2 * (4 / 187) by ring]
  refine ⟨exp_neg_lower (4 / 187) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98528269630303515 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (4 / 187) (by norm_num) 1 (by norm_num) 10 0.98528269631357295 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_10_9 : 0.96719028446402662 ≤ exp (-(kk 10 * 9)) ∧ exp (-(kk 10 * 9)) ≤ 0.96719028448730126 := by
  rw [kk_10, show log 2 / 187 * 9 = log 2 * (9 / 187) by ring]
  refine ⟨exp_neg_lower (9 / 187) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.96719028446402662 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (9 / 187) (by norm_num) 1 (by norm_num) 10 0.96719028448730126 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_10_10 : 0.96361186592150361 ≤ exp (-(kk 10 * 10)) ∧ exp (-(kk 10 * 10)) ≤ 0.96361186594726864 := by
  rw [kk_10, show log 2 / 187 * 10 = log 2 * (10 / 187) by ring]
  refine ⟨exp_neg_lower (10 / 187) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.96361186592150361 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (10 / 187) (by norm_num) 1 (by norm_num) 10 0.96361186594726864 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_10_24 : 0.91488210776075886 ≤ exp (-(kk 10 * 24)) ∧ exp (-(kk 10 * 24)) ≤ 0.91488210781946789 := by
  rw [kk_10, show log 2 / 187 * 24 = log 2 * (24 / 187) by ring]
  refine ⟨exp_neg_lower (24 / 187) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.91488210776075886 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (24 / 187) (by norm_num) 1 (by norm_num) 10 0.91488210781946789 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_10_25 : 0.91149721943917295 ≤ exp (-(kk 10 * 25)) ∧ exp (-(kk 10 * 25)) ≤ 0.91149721950010193 := by
  rw [kk_10, show log 2 / 187 * 25 = log 2 * (25 / 187) by ring]
  refine ⟨exp_neg_lower (25 / 187) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.91149721943917295 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (25 / 187) (by norm_num) 1 (by norm_num) 10 0.91149721950010193 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_10_60 : 0.80059493018540249 ≤ exp (-(kk 10 * 60)) ∧ exp (-(kk 10 * 60)) ≤ 0.80059493031389771 := by
  rw [kk_10, show log 2 / 187 * 60 = log 2 * (60 / 187) by ring]
  refine ⟨exp_neg_lower (60 / 187) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.80059493018540249 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (60 / 187) (by norm_num) 1 (by norm_num) 10 0.80059493031389771 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma X_Pb_10 : 1.0712800106092436 ≤ Pb 10 ∧ Pb 10 ≤ 1.0712800108224173 := by
  have hE := E_10_60
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold Pb
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_3_10 : 1.0754842740192216 ≤ S9 10 3 ∧ S9 10 3 ≤ 1.0754842742330539 := by
  have hE := E_10_3
  have hP := X_Pb_10
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_4_10 : 1.0768753379897357 ≤ S9 10 4 ∧ S9 10 4 ≤ 1.0768753382037785 := by
  have hE := E_10_4
  have hP := X_Pb_10
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S6_9_10 : 1.0813896812772118 ≤ S6 10 9 ∧ S6 10 9 ≤ 1.0813896814874344 := by
  have hE := E_10_9
  have hP := X_S9_4_10
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S6_10_10 : 1.0818820418315033 ≤ S6 10 10 ∧ S6 10 10 ≤ 1.0818820420413026 := by
  have hE := E_10_10
  have hP := X_S9_4_10
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S3_24_10 : 1.0729944535527335 ≤ S3 10 24 ∧ S3 10 24 ≤ 1.0729944537508053 := by
  have hE := E_10_24
  have hP := X_S6_10_10
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S3_25_10 : 1.0726410202970401 ≤ S3 10 25 ∧ S3 10 25 ≤ 1.0726410204946336 := by
  have hE := E_10_25
  have hP := X_S6_10_10
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D12_10 : 1.0735634840900318 ≤ D12 10 ∧ D12 10 ≤ 1.0735634843040610 := by
  have hE := E_10_1
  have hP := X_Pb_10
  unfold D12
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D9_1_10 : 1.0749616546148655 ≤ D9 10 1 ∧ D9 10 1 ≤ 1.0749616548291097 := by
  have hE := E_10_1
  have hP := X_D12_10
  unfold D9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D6_9_10 : 1.0795387853094525 ≤ D6 10 9 ∧ D6 10 9 ≤ 1.0795387855199144 := by
  have hE := E_10_9
  have hP := X_D9_1_10
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D6_10_10 : 1.0800379938238123 ≤ D6 10 10 ∧ D6 10 10 ≤ 1.0800379940338550 := by
  have hE := E_10_10
  have hP := X_D9_1_10
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D3_24_10 : 1.0713073670246451 ≤ D3 10 24 ∧ D3 10 24 ≤ 1.0713073672228314 := by
  have hE := E_10_24
  have hP := X_D6_10_10
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D3_25_10 : 1.0709601756655174 ≤ D3 10 25 ∧ D3 10 25 ≤ 1.0709601758632204 := by
  have hE := E_10_25
  have hP := X_D6_10_10
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
