import Marsh.P16Core

open Real

namespace Marsh.P16

lemma kk_2 : kk 2 = log 2 / (25/2) := by simp [kk, ht]
lemma E_2_1 : 0.94605764670742746 ≤ exp (-(kk 2 * 1)) ∧ exp (-(kk 2 * 1)) ≤ 0.94605764674526977 := by
  rw [kk_2, show log 2 / (25/2) * 1 = log 2 * (1 / (25/2)) by ring]
  refine ⟨exp_neg_lower (1 / (25/2)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.94605764670742746 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (1 / (25/2)) (by norm_num) 1 (by norm_num) 10 0.94605764674526977 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_2_3 : 0.84674531231374324 ≤ exp (-(kk 2 * 3)) ∧ exp (-(kk 2 * 3)) ≤ 0.84674531241535621 := by
  rw [kk_2, show log 2 / (25/2) * 3 = log 2 * (3 / (25/2)) by ring]
  refine ⟨exp_neg_lower (3 / (25/2)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.84674531231374324 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / (25/2)) (by norm_num) 1 (by norm_num) 10 0.84674531241535621 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_2_4 : 0.80106987752808184 ≤ exp (-(kk 2 * 4)) ∧ exp (-(kk 2 * 4)) ≤ 0.80106987765630910 := by
  rw [kk_2, show log 2 / (25/2) * 4 = log 2 * (4 / (25/2)) by ring]
  refine ⟨exp_neg_lower (4 / (25/2)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.80106987752808184 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (4 / (25/2)) (by norm_num) 1 (by norm_num) 10 0.80106987765630910 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_2_9 : 0.60709744208746584 ≤ exp (-(kk 2 * 9)) ∧ exp (-(kk 2 * 9)) ≤ 0.60709744241310529 := by
  rw [kk_2, show log 2 / (25/2) * 9 = log 2 * (9 / (25/2)) by ring]
  refine ⟨exp_neg_lower (9 / (25/2)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.60709744208746584 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (9 / (25/2)) (by norm_num) 1 (by norm_num) 10 0.60709744241310529 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_2_10 : 0.57434917738816954 ≤ exp (-(kk 2 * 10)) ∧ exp (-(kk 2 * 10)) ≤ 0.57434917761861762 := by
  rw [kk_2, show log 2 / (25/2) * 10 = log 2 * (10 / (25/2)) by ring]
  refine ⟨exp_neg_lower (10 / (25/2)) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.57434917738816954 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (10 / (25/2)) (by norm_num) 2 (by norm_num) 10 0.57434917761861762 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_2_24 : 0.26425451001614361 ≤ exp (-(kk 2 * 24)) ∧ exp (-(kk 2 * 24)) ≤ 0.26425451031534440 := by
  rw [kk_2, show log 2 / (25/2) * 24 = log 2 * (24 / (25/2)) by ring]
  refine ⟨exp_neg_lower (24 / (25/2)) (by norm_num) 3 (by norm_num) 10 (by norm_num) 0.26425451001614361 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (24 / (25/2)) (by norm_num) 3 (by norm_num) 10 0.26425451031534440 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_2_25 : 0.24999999987671751 ≤ exp (-(kk 2 * 25)) ∧ exp (-(kk 2 * 25)) ≤ 0.25000000019030129 := by
  rw [kk_2, show log 2 / (25/2) * 25 = log 2 * (25 / (25/2)) by ring]
  refine ⟨exp_neg_lower (25 / (25/2)) (by norm_num) 3 (by norm_num) 10 (by norm_num) 0.24999999987671751 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (25 / (25/2)) (by norm_num) 3 (by norm_num) 10 0.25000000019030129 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_2_60 : 0.035896823550901189 ≤ exp (-(kk 2 * 60)) ∧ exp (-(kk 2 * 60)) ≤ 0.035896823664917969 := by
  rw [kk_2, show log 2 / (25/2) * 60 = log 2 * (60 / (25/2)) by ring]
  refine ⟨exp_neg_lower (60 / (25/2)) (by norm_num) 7 (by norm_num) 10 (by norm_num) 0.035896823550901189 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (60 / (25/2)) (by norm_num) 7 (by norm_num) 10 0.035896823664917969 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma X_Pb_2 : 2.3399141695399010 ≤ Pb 2 ∧ Pb 2 ≤ 2.3399141697290550 := by
  have hE := E_2_60
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold Pb
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_3_2 : 2.2037554760463246 ≤ S9 2 3 ∧ S9 2 3 ≤ 2.2037554762967677 := by
  have hE := E_2_3
  have hP := X_Pb_2
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S9_4_2 : 2.1631752652934994 ≤ S9 2 4 ∧ S9 2 4 ≤ 2.1631752655589482 := by
  have hE := E_2_4
  have hP := X_Pb_2
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S6_9_2 : 1.7904253611469204 ≤ S6 2 9 ∧ S6 2 9 ≤ 1.7904253616170106 := by
  have hE := E_2_9
  have hP := X_S9_4_2
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S6_10_2 : 1.7593568117526786 ≤ S6 2 10 ∧ S6 2 10 ≤ 1.7593568121237670 := by
  have hE := E_2_10
  have hP := X_S9_4_2
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S3_24_2 : 1.1840849090913188 ≤ S3 2 24 ∧ S3 2 24 ≤ 1.1840849094233227 := by
  have hE := E_2_24
  have hP := X_S6_10_2
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S3_25_2 : 1.1729394528417763 ≤ S3 2 25 ∧ S3 2 25 ≤ 1.1729394531797364 := by
  have hE := E_2_25
  have hP := X_S6_10_2
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D12_2 : 2.3047735761691332 ≤ D12 2 ∧ D12 2 ≤ 2.3047735763727362 := by
  have hE := E_2_1
  have hP := X_Pb_2
  unfold D12
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D9_1_2 : 2.2587442113705423 ≤ D9 2 1 ∧ D9 2 1 ≤ 2.2587442115954537 := by
  have hE := E_2_1
  have hP := X_D12_2
  unfold D9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D6_9_2 : 1.8484450238532881 ≤ D6 2 9 ∧ D6 2 9 ≤ 1.8484450243298892 := by
  have hE := E_2_9
  have hP := X_D9_1_2
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D6_10_2 : 1.8142467573158826 ≤ D6 2 10 ∧ D6 2 10 ≤ 1.8142467576857120 := by
  have hE := E_2_10
  have hP := X_D9_1_2
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D3_24_2 : 1.1985898247609361 ≤ D3 2 24 ∧ D3 2 24 ≤ 1.1985898251090304 := by
  have hE := E_2_24
  have hP := X_D6_10_2
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D3_25_2 : 1.1866619392258103 ≤ D3 2 25 ∧ D3 2 25 ≤ 1.1866619395806683 := by
  have hE := E_2_25
  have hP := X_D6_10_2
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
