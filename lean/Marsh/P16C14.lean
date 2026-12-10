import Marsh.P16Core

open Real

namespace Marsh.P16

lemma kk_14 : kk 14 = log 2 / 498 := by simp [kk, ht]
lemma E_14_1 : 0.99860910638156426 ≤ exp (-(kk 14 * 1)) ∧ exp (-(kk 14 * 1)) ≤ 0.99860910638256689 := by
  rw [kk_14, show log 2 / 498 * 1 = log 2 * (1 / 498) by ring]
  refine ⟨exp_neg_lower (1 / 498) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99860910638156426 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (1 / 498) (by norm_num) 1 (by norm_num) 10 0.99860910638256689 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_14_3 : 0.99583312020906419 ≤ exp (-(kk 14 * 3)) ∧ exp (-(kk 14 * 3)) ≤ 0.99583312021206369 := by
  rw [kk_14, show log 2 / 498 * 3 = log 2 * (3 / 498) by ring]
  refine ⟨exp_neg_lower (3 / 498) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99583312020906419 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / 498) (by norm_num) 1 (by norm_num) 10 0.99583312021206369 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_14_4 : 0.99444802227713845 ≤ exp (-(kk 14 * 4)) ∧ exp (-(kk 14 * 4)) ≤ 0.99444802228113223 := by
  rw [kk_14, show log 2 / 498 * 4 = log 2 * (4 / 498) by ring]
  refine ⟨exp_neg_lower (4 / 498) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99444802227713845 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (4 / 498) (by norm_num) 1 (by norm_num) 10 0.99444802228113223 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_14_9 : 0.98755137693970514 ≤ exp (-(kk 14 * 9)) ∧ exp (-(kk 14 * 9)) ≤ 0.98755137694862881 := by
  rw [kk_14, show log 2 / 498 * 9 = log 2 * (9 / 498) by ring]
  refine ⟨exp_neg_lower (9 / 498) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98755137693970514 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (9 / 498) (by norm_num) 1 (by norm_num) 10 0.98755137694862881 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_14_10 : 0.98617779803164228 ≤ exp (-(kk 14 * 10)) ∧ exp (-(kk 14 * 10)) ≤ 0.98617779804154367 := by
  rw [kk_14, show log 2 / 498 * 10 = log 2 * (10 / 498) by ring]
  refine ⟨exp_neg_lower (10 / 498) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98617779803164228 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (10 / 498) (by norm_num) 1 (by norm_num) 10 0.98617779804154367 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_14_24 : 0.96714709199901185 ≤ exp (-(kk 14 * 24)) ∧ exp (-(kk 14 * 24)) ≤ 0.96714709202231661 := by
  rw [kk_14, show log 2 / 498 * 24 = log 2 * (24 / 498) by ring]
  refine ⟨exp_neg_lower (24 / 498) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.96714709199901185 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (24 / 498) (by norm_num) 1 (by norm_num) 10 0.96714709202231661 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_14_25 : 0.96580189328066174 ≤ exp (-(kk 14 * 25)) ∧ exp (-(kk 14 * 25)) ≤ 0.96580189330490377 := by
  rw [kk_14, show log 2 / 498 * 25 = log 2 * (25 / 498) by ring]
  refine ⟨exp_neg_lower (25 / 498) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.96580189328066174 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (25 / 498) (by norm_num) 1 (by norm_num) 10 0.96580189330490377 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_14_60 : 0.91988031616179414 ≤ exp (-(kk 14 * 60)) ∧ exp (-(kk 14 * 60)) ≤ 0.91988031621720863 := by
  rw [kk_14, show log 2 / 498 * 60 = log 2 * (60 / 498) by ring]
  refine ⟨exp_neg_lower (60 / 498) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.91988031616179414 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (60 / 498) (by norm_num) 1 (by norm_num) 10 0.91988031621720863 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma X_Pb_14 : 0.87338555539565088 ≤ Pb 14 ∧ Pb 14 ≤ 0.87338555548758353 := by
  have hE := E_14_60
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold Pb
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_3_14 : 0.87579435128295376 ≤ S9 14 3 ∧ S9 14 3 ≤ 0.87579435137623730 := by
  have hE := E_14_3
  have hP := X_Pb_14
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_4_14 : 0.87659505069578511 ≤ S9 14 4 ∧ S9 14 4 ≤ 0.87659505078951610 := by
  have hE := E_14_4
  have hP := X_Pb_14
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S6_9_14 : 0.88080109123230527 ≤ S6 14 9 ∧ S6 14 9 ≤ 0.88080109132788451 := by
  have hE := E_14_9
  have hP := X_S9_4_14
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S6_10_14 : 0.88126518501516528 ≤ S6 14 10 ∧ S6 14 10 ≤ 0.88126518511094612 := by
  have hE := E_14_10
  have hP := X_S9_4_14
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S3_24_14 : 0.88442569439014817 ≤ S3 14 24 ∧ S3 14 24 ≤ 0.88442569448502430 := by
  have hE := E_14_24
  have hP := X_S6_10_14
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S3_25_14 : 0.88455510494827856 ≤ S3 14 25 ∧ S3 14 25 ≤ 0.88455510504311601 := by
  have hE := E_14_25
  have hP := X_S6_10_14
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D12_14 : 0.87451924697463922 ≤ D12 14 ∧ D12 14 ≤ 0.87451924706726124 := by
  have hE := E_14_1
  have hP := X_Pb_14
  unfold D12
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D9_1_14 : 0.87532171992191456 ≤ D9 14 1 ∧ D9 14 1 ≤ 0.87532172001498623 := by
  have hE := E_14_1
  have hP := X_D12_14
  unfold D9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D6_9_14 : 0.87954361167325835 ≤ D6 14 9 ∧ D6 14 9 ≤ 0.87954361176819783 := by
  have hE := E_14_9
  have hP := X_D9_1_14
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D6_10_14 : 0.88000945447641109 ≤ D6 14 10 ∧ D6 14 10 ≤ 0.88000945457155432 := by
  have hE := E_14_10
  have hP := X_D9_1_14
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D3_24_14 : 0.88321121825122844 ≤ D3 14 24 ∧ D3 14 24 ≤ 0.88321121834551717 := by
  have hE := E_14_24
  have hP := X_D6_10_14
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D3_25_14 : 0.88334231801646898 ≤ D3 14 25 ∧ D3 14 25 ≤ 0.88334231811072107 := by
  have hE := E_14_25
  have hP := X_D6_10_14
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
end Marsh.P16
