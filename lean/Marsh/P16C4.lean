import Marsh.P16Core

open Real

namespace Marsh.P16

lemma kk_4 : kk 4 = log 2 / 27 := by simp [kk, ht]
lemma E_4_1 : 0.97465460911376554 ≤ exp (-(kk 4 * 1)) ∧ exp (-(kk 4 * 1)) ≤ 0.97465460913181471 := by
  rw [kk_4, show log 2 / 27 * 1 = log 2 * (1 / 27) by ring]
  refine ⟨exp_neg_lower (1 / 27) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.97465460911376554 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (1 / 27) (by norm_num) 1 (by norm_num) 10 0.97465460913181471 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_4_3 : 0.92587471226259481 ≤ exp (-(kk 4 * 3)) ∧ exp (-(kk 4 * 3)) ≤ 0.92587471231403230 := by
  rw [kk_4, show log 2 / 27 * 3 = log 2 * (3 / 27) by ring]
  refine ⟨exp_neg_lower (3 / 27) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.92587471226259481 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / 27) (by norm_num) 1 (by norm_num) 10 0.92587471231403230 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_4_4 : 0.90240805576861948 ≤ exp (-(kk 4 * 4)) ∧ exp (-(kk 4 * 4)) ≤ 0.90240805583546457 := by
  rw [kk_4, show log 2 / 27 * 4 = log 2 * (4 / 27) by ring]
  refine ⟨exp_neg_lower (4 / 27) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.90240805576861948 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (4 / 27) (by norm_num) 1 (by norm_num) 10 0.90240805583546457 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_4_9 : 0.79370052592058331 ≤ exp (-(kk 4 * 9)) ∧ exp (-(kk 4 * 9)) ≤ 0.79370052605294953 := by
  rw [kk_4, show log 2 / 27 * 9 = log 2 * (9 / 27) by ring]
  refine ⟨exp_neg_lower (9 / 27) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.79370052592058331 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (9 / 27) (by norm_num) 1 (by norm_num) 10 0.79370052605294953 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_4_10 : 0.77358387584450641 ≤ exp (-(kk 4 * 10)) ∧ exp (-(kk 4 * 10)) ≤ 0.77358387598798825 := by
  rw [kk_4, show log 2 / 27 * 10 = log 2 * (10 / 27) by ring]
  refine ⟨exp_neg_lower (10 / 27) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.77358387584450641 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (10 / 27) (by norm_num) 1 (by norm_num) 10 0.77358387598798825 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_4_24 : 0.54002986933080046 ≤ exp (-(kk 4 * 24)) ∧ exp (-(kk 4 * 24)) ≤ 0.54002986957266607 := by
  rw [kk_4, show log 2 / 27 * 24 = log 2 * (24 / 27) by ring]
  refine ⟨exp_neg_lower (24 / 27) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.54002986933080046 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (24 / 27) (by norm_num) 2 (by norm_num) 10 0.54002986957266607 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_4_25 : 0.52634260120231549 ≤ exp (-(kk 4 * 25)) ∧ exp (-(kk 4 * 25)) ≤ 0.52634260144867352 := by
  rw [kk_4, show log 2 / 27 * 25 = log 2 * (25 / 27) by ring]
  refine ⟨exp_neg_lower (25 / 27) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.52634260120231549 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (25 / 27) (by norm_num) 2 (by norm_num) 10 0.52634260144867352 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_4_60 : 0.21431099559820728 ≤ exp (-(kk 4 * 60)) ∧ exp (-(kk 4 * 60)) ≤ 0.21431099584900786 := by
  rw [kk_4, show log 2 / 27 * 60 = log 2 * (60 / 27) by ring]
  refine ⟨exp_neg_lower (60 / 27) (by norm_num) 4 (by norm_num) 10 (by norm_num) 0.21431099559820728 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (60 / 27) (by norm_num) 4 (by norm_num) 10 0.21431099584900786 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma X_Pb_4 : 2.0439250578864959 ≤ Pb 4 ∧ Pb 4 ≤ 2.0439250583025742 := by
  have hE := E_4_60
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold Pb
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_3_4 : 2.0000089338733151 ≤ S9 4 3 ∧ S9 4 3 ≤ 2.0000089342890261 := by
  have hE := E_4_3
  have hP := X_Pb_4
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S9_4_4 : 1.9861059241418049 ≤ S9 4 4 ∧ S9 4 4 ≤ 1.9861059245568804 := by
  have hE := E_4_4
  have hP := X_Pb_4
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S6_9_4 : 1.8269172199121436 ≤ S6 4 9 ∧ S6 4 9 ≤ 1.8269172203437283 := by
  have hE := E_4_9
  have hP := X_S9_4_4
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S6_10_4 : 1.8113944296901025 ≤ S6 4 10 ∧ S6 4 10 ≤ 1.8113944301219144 := by
  have hE := E_4_10
  have hP := X_S9_4_4
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S3_24_4 : 1.4278127208869163 ≤ S3 4 24 ∧ S3 4 24 ≤ 1.4278127213218061 := by
  have hE := E_4_24
  have hP := X_S6_10_4
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S3_25_4 : 1.4163985325570496 ≤ S3 4 25 ∧ S3 4 25 ≤ 1.4163985329897754 := by
  have hE := E_4_25
  have hP := X_S6_10_4
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D12_4 : 2.0349158344657009 ≤ D12 4 ∧ D12 4 ≤ 2.0349158348776493 := by
  have hE := E_4_1
  have hP := X_Pb_4
  unfold D12
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D9_1_4 : 2.0201280956940498 ≤ D9 4 1 ∧ D9 4 1 ≤ 2.0201280961060880 := by
  have hE := E_4_1
  have hP := X_D12_4
  unfold D9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D6_9_4 : 1.8539206353661207 ≤ D6 4 9 ∧ D6 4 9 ≤ 1.8539206357997980 := by
  have hE := E_4_9
  have hP := X_D9_1_4
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D6_10_4 : 1.8377134330241348 ≤ D6 4 10 ∧ D6 4 10 ≤ 1.8377134334584787 := by
  have hE := E_4_10
  have hP := X_D9_1_4
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D3_24_4 : 1.4420257688183107 ≤ D3 4 24 ∧ D3 4 24 ≤ 1.4420257692609335 := by
  have hE := E_4_24
  have hP := X_D6_10_4
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D3_25_4 : 1.4302513452329365 ≤ D3 4 25 ∧ D3 4 25 ≤ 1.4302513456734789 := by
  have hE := E_4_25
  have hP := X_D6_10_4
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
