import Marsh.P16Core

open Real

namespace Marsh.P16

lemma kk_9 : kk 9 = log 2 / 146 := by simp [kk, ht]
lemma E_9_1 : 0.99526366853049284 ≤ exp (-(kk 9 * 1)) ∧ exp (-(kk 9 * 1)) ≤ 0.99526366853390129 := by
  rw [kk_9, show log 2 / 146 * 1 = log 2 * (1 / 146) by ring]
  refine ⟨exp_neg_lower (1 / 146) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99526366853049284 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (1 / 146) (by norm_num) 1 (by norm_num) 10 0.99526366853390129 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_9_3 : 0.98585819784949958 ≤ exp (-(kk 9 * 3)) ∧ exp (-(kk 9 * 3)) ≤ 0.98585819785962827 := by
  rw [kk_9, show log 2 / 146 * 3 = log 2 * (3 / 146) by ring]
  refine ⟨exp_neg_lower (3 / 146) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98585819784949958 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / 146) (by norm_num) 1 (by norm_num) 10 0.98585819785962827 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_9_4 : 0.98118884664255338 ≤ exp (-(kk 9 * 4)) ∧ exp (-(kk 9 * 4)) ≤ 0.98118884665599434 := by
  rw [kk_9, show log 2 / 146 * 4 = log 2 * (4 / 146) by ring]
  refine ⟨exp_neg_lower (4 / 146) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98118884664255338 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (4 / 146) (by norm_num) 1 (by norm_num) 10 0.98118884665599434 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_9_9 : 0.95817173702564491 ≤ exp (-(kk 9 * 9)) ∧ exp (-(kk 9 * 9)) ≤ 0.95817173705517761 := by
  rw [kk_9, show log 2 / 146 * 9 = log 2 * (9 / 146) by ring]
  refine ⟨exp_neg_lower (9 / 146) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.95817173702564491 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (9 / 146) (by norm_num) 1 (by norm_num) 10 0.95817173705517761 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_9_10 : 0.95363351807437802 ≤ exp (-(kk 9 * 10)) ∧ exp (-(kk 9 * 10)) ≤ 0.95363351810703671 := by
  rw [kk_9, show log 2 / 146 * 10 = log 2 * (10 / 146) by ring]
  refine ⟨exp_neg_lower (10 / 146) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.95363351807437802 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (10 / 146) (by norm_num) 1 (by norm_num) 10 0.95363351810703671 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_9_24 : 0.89230970627156425 ≤ exp (-(kk 9 * 24)) ∧ exp (-(kk 9 * 24)) ≤ 0.89230970634490487 := by
  rw [kk_9, show log 2 / 146 * 24 = log 2 * (24 / 146) by ring]
  refine ⟨exp_neg_lower (24 / 146) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.89230970627156425 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (24 / 146) (by norm_num) 1 (by norm_num) 10 0.89230970634490487 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_9_25 : 0.88808343172920355 ≤ exp (-(kk 9 * 25)) ∧ exp (-(kk 9 * 25)) ≤ 0.88808343180523824 := by
  rw [kk_9, show log 2 / 146 * 25 = log 2 * (25 / 146) by ring]
  refine ⟨exp_neg_lower (25 / 146) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.88808343172920355 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (25 / 146) (by norm_num) 1 (by norm_num) 10 0.88808343180523824 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_9_60 : 0.75212329992365362 ≤ exp (-(kk 9 * 60)) ∧ exp (-(kk 9 * 60)) ≤ 0.75212330007880270 := by
  rw [kk_9, show log 2 / 146 * 60 = log 2 * (60 / 146) by ring]
  refine ⟨exp_neg_lower (60 / 146) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.75212329992365362 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (60 / 146) (by norm_num) 1 (by norm_num) 10 0.75212330007880270 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma X_Pb_9 : 1.1516944451692663 ≤ Pb 9 ∧ Pb 9 ≤ 1.1516944454266587 := by
  have hE := E_9_60
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold Pb
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_3_9 : 1.1559337693267962 ≤ S9 9 3 ∧ S9 9 3 ≤ 1.1559337695835850 := by
  have hE := E_9_3
  have hP := X_Pb_9
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_4_9 : 1.1573335126665115 ≤ S9 9 4 ∧ S9 9 4 ≤ 1.1573335129230914 := by
  have hE := E_9_4
  have hP := X_Pb_9
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S6_9_9 : 1.1597233071976513 ≤ S6 9 9 ∧ S6 9 9 ≤ 1.1597233074451863 := by
  have hE := E_9_9
  have hP := X_S9_4_9
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S6_10_9 : 1.1599825914724415 ≤ S6 9 10 ∧ S6 9 10 ≤ 1.1599825917189907 := by
  have hE := E_9_10
  have hP := X_S9_4_9
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S3_24_9 : 1.1403274338167550 ≤ S3 9 24 ∧ S3 9 24 ≤ 1.1403274340501392 := by
  have hE := E_9_24
  have hP := X_S6_10_9
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S3_25_9 : 1.1395560728189312 ≤ S3 9 25 ∧ S3 9 25 ≤ 1.1395560730517650 := by
  have hE := E_9_25
  have hP := X_S6_10_9
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D12_9 : 1.1542367779108492 ≤ D12 9 ∧ D12 9 ≤ 1.1542367781688522 := by
  have hE := E_9_1
  have hP := X_Pb_9
  unfold D12
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D9_1_9 : 1.1556445587644055 ≤ D9 9 1 ∧ D9 9 1 ≤ 1.1556445590221997 := by
  have hE := E_9_1
  have hP := X_D12_9
  unfold D9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D6_9_9 : 1.1581049993034643 ≤ D6 9 9 ∧ D6 9 9 ≤ 1.1581049995522127 := by
  have hE := E_9_9
  have hP := X_D9_1_9
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D6_10_9 : 1.1583719484208555 ≤ D6 9 10 ∧ D6 9 10 ≤ 1.1583719486686179 := by
  have hE := E_9_10
  have hP := X_D9_1_9
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D3_24_9 : 1.1388902413884860 ≤ D3 9 24 ∧ D3 9 24 ≤ 1.1388902416228346 := by
  have hE := E_9_24
  have hP := X_D6_10_9
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D3_25_9 : 1.1381256874103879 ≤ D3 9 25 ∧ D3 9 25 ≤ 1.1381256876441767 := by
  have hE := E_9_25
  have hP := X_D6_10_9
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
