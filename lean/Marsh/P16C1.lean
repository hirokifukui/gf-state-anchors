import Marsh.P16Core

open Real

namespace Marsh.P16

lemma kk_1 : kk 1 = log 2 / 8 := by simp [kk, ht]
lemma E_1_1 : 0.91700404317715484 ≤ exp (-(kk 1 * 1)) ∧ exp (-(kk 1 * 1)) ≤ 0.91700404323446760 := by
  rw [kk_1, show log 2 / 8 * 1 = log 2 * (1 / 8) by ring]
  refine ⟨exp_neg_lower (1 / 8) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.91700404317715484 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (1 / 8) (by norm_num) 1 (by norm_num) 10 0.91700404323446760 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_1_3 : 0.77110541263453761 ≤ exp (-(kk 1 * 3)) ∧ exp (-(kk 1 * 3)) ≤ 0.77110541277937364 := by
  rw [kk_1, show log 2 / 8 * 3 = log 2 * (3 / 8) by ring]
  refine ⟨exp_neg_lower (3 / 8) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.77110541263453761 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / 8) (by norm_num) 1 (by norm_num) 10 0.77110541277937364 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_1_4 : 0.70710678110144265 ≤ exp (-(kk 1 * 4)) ∧ exp (-(kk 1 * 4)) ≤ 0.70710678128200861 := by
  rw [kk_1, show log 2 / 8 * 4 = log 2 * (4 / 8) by ring]
  refine ⟨exp_neg_lower (4 / 8) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.70710678110144265 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (4 / 8) (by norm_num) 1 (by norm_num) 10 0.70710678128200861 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_1_9 : 0.45850202147763156 ≤ exp (-(kk 1 * 9)) ∧ exp (-(kk 1 * 9)) ≤ 0.45850202175081995 := by
  rw [kk_1, show log 2 / 8 * 9 = log 2 * (9 / 8) by ring]
  refine ⟨exp_neg_lower (9 / 8) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.45850202147763156 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (9 / 8) (by norm_num) 2 (by norm_num) 10 0.45850202175081995 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_1_10 : 0.42044820749862480 ≤ exp (-(kk 1 * 10)) ∧ exp (-(kk 1 * 10)) ≤ 0.42044820779988920 := by
  rw [kk_1, show log 2 / 8 * 10 = log 2 * (10 / 8) by ring]
  refine ⟨exp_neg_lower (10 / 8) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.42044820749862480 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (10 / 8) (by norm_num) 2 (by norm_num) 10 0.42044820779988920 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_1_24 : 0.12499999990890934 ≤ exp (-(kk 1 * 24)) ∧ exp (-(kk 1 * 24)) ≤ 0.12500000011575836 := by
  rw [kk_1, show log 2 / 8 * 24 = log 2 * (24 / 8) by ring]
  refine ⟨exp_neg_lower (24 / 8) (by norm_num) 5 (by norm_num) 10 (by norm_num) 0.12499999990890934 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (24 / 8) (by norm_num) 5 (by norm_num) 10 0.12500000011575836 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_1_25 : 0.11462550531318484 ≤ exp (-(kk 1 * 25)) ∧ exp (-(kk 1 * 25)) ≤ 0.11462550551851682 := by
  rw [kk_1, show log 2 / 8 * 25 = log 2 * (25 / 8) by ring]
  refine ⟨exp_neg_lower (25 / 8) (by norm_num) 5 (by norm_num) 10 (by norm_num) 0.11462550531318484 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (25 / 8) (by norm_num) 5 (by norm_num) 10 0.11462550551851682 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_1_60 : 0.0055242717177531948 ≤ exp (-(kk 1 * 60)) ∧ exp (-(kk 1 * 60)) ≤ 0.0055242717448517023 := by
  rw [kk_1, show log 2 / 8 * 60 = log 2 * (60 / 8) by ring]
  refine ⟨exp_neg_lower (60 / 8) (by norm_num) 11 (by norm_num) 10 (by norm_num) 0.0055242717177531948 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (60 / 8) (by norm_num) 11 (by norm_num) 10 0.0055242717448517023 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma X_Pb_1 : 2.3903022331752910 ≤ Pb 1 ∧ Pb 1 ≤ 2.3903022332202475 := by
  have hE := E_1_60
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold Pb
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_3_1 : 2.1754079298734750 ≤ S9 1 3 ∧ S9 1 3 ≤ 2.1754079300441185 := by
  have hE := E_1_3
  have hP := X_Pb_1
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S9_4_1 : 2.1153237597152023 ≤ S9 1 4 ∧ S9 1 4 ≤ 2.1153237599165131 := by
  have hE := E_1_4
  have hP := X_Pb_1
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S6_9_1 : 1.6275116453912092 ≤ S6 1 9 ∧ S6 1 9 ≤ 1.6275116457296143 := by
  have hE := E_1_9
  have hP := X_S9_4_1
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S6_10_1 : 1.5932306098352761 ≤ S6 1 10 ∧ S6 1 10 ≤ 1.5932306101913130 := by
  have hE := E_1_10
  have hP := X_S9_4_1
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S3_24_1 : 1.0544374511733191 ≤ S3 1 24 ∧ S3 1 24 ≤ 1.0544374513451940 := by
  have hE := E_1_24
  have hP := X_S6_10_1
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S3_25_1 : 1.0480492149308393 ≤ S3 1 25 ∧ S3 1 25 ≤ 1.0480492150980862 := by
  have hE := E_1_25
  have hP := X_S6_10_1
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D12_1 : 2.3320527464659230 ≤ D12 1 ∧ D12 1 ≤ 2.3320527465473725 := by
  have hE := E_1_1
  have hP := X_Pb_1
  unfold D12
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D9_1_1 : 2.2589676898734243 ≤ D9 1 1 ∧ D9 1 1 ≤ 2.2589676899985828 := by
  have hE := E_1_1
  have hP := X_D12_1
  unfold D9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D6_9_1 : 1.6933726777417457 ≤ D6 1 9 ∧ D6 1 9 ≤ 1.6933726780844767 := by
  have hE := E_1_9
  have hP := X_D9_1_1
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D6_10_1 : 1.6536254427883582 ≤ D6 1 10 ∧ D6 1 10 ≤ 1.6536254431556518 := by
  have hE := E_1_10
  have hP := X_D9_1_1
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D3_24_1 : 1.0619868052869530 ≤ D3 1 24 ∧ D3 1 24 ≤ 1.0619868054727275 := by
  have hE := E_1_24
  have hP := X_D6_10_1
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D3_25_1 : 1.0549720031763917 ≤ D3 1 25 ∧ D3 1 25 ≤ 1.0549720033573300 := by
  have hE := E_1_25
  have hP := X_D6_10_1
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
