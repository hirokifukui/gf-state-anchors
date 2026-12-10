import Marsh.P16Core

open Real

namespace Marsh.P16

lemma kk_8 : kk 8 = log 2 / 109 := by simp [kk, ht]
lemma E_8_1 : 0.99366102814547841 ≤ exp (-(kk 8 * 1)) ∧ exp (-(kk 8 * 1)) ≤ 0.99366102815003650 := by
  rw [kk_8, show log 2 / 109 * 1 = log 2 * (1 / 109) by ring]
  refine ⟨exp_neg_lower (1 / 109) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99366102814547841 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (1 / 109) (by norm_num) 1 (by norm_num) 10 0.99366102815003650 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_8_3 : 0.98110337741280916 ≤ exp (-(kk 8 * 3)) ∧ exp (-(kk 8 * 3)) ≤ 0.98110337742631059 := by
  rw [kk_8, show log 2 / 109 * 3 = log 2 * (3 / 109) by ring]
  refine ⟨exp_neg_lower (3 / 109) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98110337741280916 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / 109) (by norm_num) 1 (by norm_num) 10 0.98110337742631059 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_8_4 : 0.97488419071701329 ≤ exp (-(kk 8 * 4)) ∧ exp (-(kk 8 * 4)) ≤ 0.97488419073490109 := by
  rw [kk_8, show log 2 / 109 * 4 = log 2 * (4 / 109) by ring]
  refine ⟨exp_neg_lower (4 / 109) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.97488419071701329 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (4 / 109) (by norm_num) 1 (by norm_num) 10 0.97488419073490109 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_8_9 : 0.94437463162372583 ≤ exp (-(kk 8 * 9)) ∧ exp (-(kk 8 * 9)) ≤ 0.94437463166271379 := by
  rw [kk_8, show log 2 / 109 * 9 = log 2 * (9 / 109) by ring]
  refine ⟨exp_neg_lower (9 / 109) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.94437463162372583 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (9 / 109) (by norm_num) 1 (by norm_num) 10 0.94437463166271379 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_8_10 : 0.93838826741373884 ≤ exp (-(kk 8 * 10)) ∧ exp (-(kk 8 * 10)) ≤ 0.93838826745678419 := by
  rw [kk_8, show log 2 / 109 * 10 = log 2 * (10 / 109) by ring]
  refine ⟨exp_neg_lower (10 / 109) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.93838826741373884 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (10 / 109) (by norm_num) 1 (by norm_num) 10 0.93838826745678419 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_8_24 : 0.85845624843474077 ≤ exp (-(kk 8 * 24)) ∧ exp (-(kk 8 * 24)) ≤ 0.85845624852925126 := by
  rw [kk_8, show log 2 / 109 * 24 = log 2 * (24 / 109) by ring]
  refine ⟨exp_neg_lower (24 / 109) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.85845624843474077 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (24 / 109) (by norm_num) 1 (by norm_num) 10 0.85845624852925126 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_8_25 : 0.85301451843757470 ≤ exp (-(kk 8 * 25)) ∧ exp (-(kk 8 * 25)) ≤ 0.85301451853539975 := by
  rw [kk_8, show log 2 / 109 * 25 = log 2 * (25 / 109) by ring]
  refine ⟨exp_neg_lower (25 / 109) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.85301451843757470 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (25 / 109) (by norm_num) 1 (by norm_num) 10 0.85301451853539975 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_8_60 : 0.68280299148900950 ≤ exp (-(kk 8 * 60)) ∧ exp (-(kk 8 * 60)) ≤ 0.68280299168617802 := by
  rw [kk_8, show log 2 / 109 * 60 = log 2 * (60 / 109) by ring]
  refine ⟨exp_neg_lower (60 / 109) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.68280299148900950 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (60 / 109) (by norm_num) 1 (by norm_num) 10 0.68280299168617802 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma X_Pb_8 : 1.2666968367926306 ≤ Pb 8 ∧ Pb 8 ≤ 1.2666968371197333 := by
  have hE := E_8_60
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold Pb
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_3_8 : 1.2701883688296392 ≤ S9 8 3 ∧ S9 8 3 ≤ 1.2701883691530555 := by
  have hE := E_8_3
  have hP := X_Pb_8
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_4_8 : 1.2713374889696280 ≤ S9 8 4 ∧ S9 8 4 ≤ 1.2713374892918205 := by
  have hE := E_8_4
  have hP := X_Pb_8
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S6_9_8 : 1.2681740470709536 ≤ S6 8 9 ∧ S6 8 9 ≤ 1.2681740473774413 := by
  have hE := E_8_9
  have hP := X_S9_4_8
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S6_10_8 : 1.2678335996111813 ≤ S6 8 10 ∧ S6 8 10 ≤ 1.2678335999159711 := by
  have hE := E_8_10
  have hP := X_S9_4_8
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S3_24_8 : 1.2267340217729671 ≤ S3 8 24 ∧ S3 8 24 ≤ 1.2267340220620586 := by
  have hE := E_8_24
  have hP := X_S6_10_8
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S3_25_8 : 1.2251539251376878 ≤ S3 8 25 ∧ S3 8 25 ≤ 1.2251539254260832 := by
  have hE := E_8_25
  have hP := X_S6_10_8
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D12_8 : 1.2693704259843566 ≤ D12 8 ∧ D12 8 ≤ 1.2693704263113083 := by
  have hE := E_8_1
  have hP := X_Pb_8
  unfold D12
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D9_1_8 : 1.2705247310410165 ≤ D9 8 1 ∧ D9 8 1 ≤ 1.2705247313667258 := by
  have hE := E_8_1
  have hP := X_D12_8
  unfold D9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D6_9_8 : 1.2674064991015218 ≤ D6 8 9 ∧ D6 8 9 ≤ 1.2674064994112991 := by
  have hE := E_8_9
  have hP := X_D9_1_8
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D6_10_8 : 1.2670709171067248 ≤ D6 8 10 ∧ D6 8 10 ≤ 1.2670709174147797 := by
  have hE := E_8_10
  have hP := X_D9_1_8
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D3_24_8 : 1.2260792922114446 ≤ D3 8 24 ∧ D3 8 24 ≤ 1.2260792925032669 := by
  have hE := E_8_24
  have hP := X_D6_10_8
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D3_25_8 : 1.2245033458884281 ≤ D3 8 25 ∧ D3 8 25 ≤ 1.2245033461795340 := by
  have hE := E_8_25
  have hP := X_D6_10_8
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
