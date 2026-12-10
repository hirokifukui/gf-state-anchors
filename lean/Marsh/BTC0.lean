import Marsh.BTCore

open Real

namespace Marsh.P16

lemma kkb_0 : kk 0 = log 2 / 5 := by simp [kk, ht]
lemma Eb_0_2 : 0.75785828318239654 ≤ exp (-(kk 0 * 2)) ∧ exp (-(kk 0 * 2)) ≤ 0.75785828333443557 := by
  rw [kkb_0, show log 2 / 5 * 2 = log 2 * (2 / 5) by ring]
  exact ⟨exp_neg_lower (2 / 5) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.75785828318239654 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (2 / 5) (by norm_num) 1 (by norm_num) 10 0.75785828333443557 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_0_3 : 0.65975395529029125 ≤ exp (-(kk 0 * 3)) ∧ exp (-(kk 0 * 3)) ≤ 0.65975395550864239 := by
  rw [kkb_0, show log 2 / 5 * 3 = log 2 * (3 / 5) by ring]
  exact ⟨exp_neg_lower (3 / 5) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.65975395529029125 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / 5) (by norm_num) 1 (by norm_num) 10 0.65975395550864239 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_0_6 : 0.43527528152118363 ≤ exp (-(kk 0 * 6)) ∧ exp (-(kk 0 * 6)) ≤ 0.43527528180929967 := by
  rw [kkb_0, show log 2 / 5 * 6 = log 2 * (6 / 5) by ring]
  exact ⟨exp_neg_lower (6 / 5) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.43527528152118363 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (6 / 5) (by norm_num) 2 (by norm_num) 10 0.43527528180929967 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_0_7 : 0.37892914149522643 ≤ exp (-(kk 0 * 7)) ∧ exp (-(kk 0 * 7)) ≤ 0.37892914186274293 := by
  rw [kkb_0, show log 2 / 5 * 7 = log 2 * (7 / 5) by ring]
  exact ⟨exp_neg_lower (7 / 5) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.37892914149522643 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (7 / 5) (by norm_num) 2 (by norm_num) 10 0.37892914186274293 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_0_15 : 0.12499999990890934 ≤ exp (-(kk 0 * 15)) ∧ exp (-(kk 0 * 15)) ≤ 0.12500000011575836 := by
  rw [kkb_0, show log 2 / 5 * 15 = log 2 * (15 / 5) by ring]
  exact ⟨exp_neg_lower (15 / 5) (by norm_num) 5 (by norm_num) 10 (by norm_num) 0.12499999990890934 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (15 / 5) (by norm_num) 5 (by norm_num) 10 0.12500000011575836 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_0_16 : 0.10881882032677282 ≤ exp (-(kk 0 * 16)) ∧ exp (-(kk 0 * 16)) ≤ 0.10881882053212207 := by
  rw [kkb_0, show log 2 / 5 * 16 = log 2 * (16 / 5) by ring]
  exact ⟨exp_neg_lower (16 / 5) (by norm_num) 5 (by norm_num) 10 (by norm_num) 0.10881882032677282 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (16 / 5) (by norm_num) 5 (by norm_num) 10 0.10881882053212207 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_0_29 : 0.017948411771317904 ≤ exp (-(kk 0 * 29)) ∧ exp (-(kk 0 * 29)) ≤ 0.017948411833276859 := by
  rw [kkb_0, show log 2 / 5 * 29 = log 2 * (29 / 5) by ring]
  exact ⟨exp_neg_lower (29 / 5) (by norm_num) 9 (by norm_num) 10 (by norm_num) 0.017948411771317904 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (29 / 5) (by norm_num) 9 (by norm_num) 10 0.017948411833276859 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_0_30 : 0.015624999976884534 ≤ exp (-(kk 0 * 30)) ∧ exp (-(kk 0 * 30)) ≤ 0.015625000035681492 := by
  rw [kkb_0, show log 2 / 5 * 30 = log 2 * (30 / 5) by ring]
  exact ⟨exp_neg_lower (30 / 5) (by norm_num) 9 (by norm_num) 10 (by norm_num) 0.015624999976884534 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (30 / 5) (by norm_num) 9 (by norm_num) 10 0.015625000035681492 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_0_31 : 0.013602352530550340 ≤ exp (-(kk 0 * 31)) ∧ exp (-(kk 0 * 31)) ≤ 0.013602352586903517 := by
  rw [kkb_0, show log 2 / 5 * 31 = log 2 * (31 / 5) by ring]
  exact ⟨exp_neg_lower (31 / 5) (by norm_num) 9 (by norm_num) 10 (by norm_num) 0.013602352530550340 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (31 / 5) (by norm_num) 9 (by norm_num) 10 0.013602352586903517 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_0_32 : 0.011841535656860653 ≤ exp (-(kk 0 * 32)) ∧ exp (-(kk 0 * 32)) ≤ 0.011841535711458460 := by
  rw [kkb_0, show log 2 / 5 * 32 = log 2 * (32 / 5) by ring]
  exact ⟨exp_neg_lower (32 / 5) (by norm_num) 9 (by norm_num) 10 (by norm_num) 0.011841535656860653 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (32 / 5) (by norm_num) 9 (by norm_num) 10 0.011841535711458460 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_0_71 : 0.000053134189465221883 ≤ exp (-(kk 0 * 71)) ∧ exp (-(kk 0 * 71)) ≤ 0.000053134190006586695 := by
  rw [kkb_0, show log 2 / 5 * 71 = log 2 * (71 / 5) by ring]
  exact ⟨exp_neg_lower (71 / 5) (by norm_num) 20 (by norm_num) 10 (by norm_num) 0.000053134189465221883 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (71 / 5) (by norm_num) 20 (by norm_num) 10 0.000053134190006586695 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_0_72 : 0.000046255998566127578 ≤ exp (-(kk 0 * 72)) ∧ exp (-(kk 0 * 72)) ≤ 0.000046255999062350304 := by
  rw [kkb_0, show log 2 / 5 * 72 = log 2 * (72 / 5) by ring]
  exact ⟨exp_neg_lower (72 / 5) (by norm_num) 20 (by norm_num) 10 (by norm_num) 0.000046255998566127578 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (72 / 5) (by norm_num) 20 (by norm_num) 10 0.000046255999062350304 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Xb_B71_0 : 2.3993788503787790 ≤ B71 0 ∧ B71 0 ≤ 2.3993788503796772 := by
  have hE := Eb_0_71
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B71
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A9_6_0 : 1.8640695975308891 ≤ A9 0 6 ∧ A9 0 6 ≤ 1.8640695978043887 := by
  have hE := Eb_0_6
  have hP := Xb_B71_0
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A9_7_0 : 1.8106584236771822 ≤ A9 0 7 ∧ A9 0 7 ≤ 1.8106584240258959 := by
  have hE := Eb_0_7
  have hP := Xb_B71_0
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A6_15_0 : 1.2889909279053403 ≤ A6 0 15 ∧ A6 0 15 ≤ 1.2889909280722512 := by
  have hE := Eb_0_15
  have hP := Xb_A9_7_0
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A6_16_0 : 1.2793438474134901 ≤ A6 0 16 ∧ A6 0 16 ≤ 1.2793438475738643 := by
  have hE := Eb_0_16
  have hP := Xb_A9_7_0
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A3_29_0 : 0.98288520996160462 ≤ A3 0 29 ∧ A3 0 29 ≤ 0.98288520998318707 := by
  have hE := Eb_0_29
  have hP := Xb_A6_16_0
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A3_30_0 : 0.98218382573385775 ≤ A3 0 30 ∧ A3 0 30 ≤ 0.98218382575411305 := by
  have hE := Eb_0_30
  have hP := Xb_A6_16_0
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_B72_0 : 2.3993902612975555 ≤ B72 0 ∧ B72 0 ≤ 2.3993902612983788 := by
  have hE := Eb_0_72
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B72
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C9_2_0 : 2.1698584953956236 ≤ C9 0 2 ∧ C9 0 2 ≤ 2.1698584955403690 := by
  have hE := Eb_0_2
  have hP := Xb_B72_0
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C9_3_0 : 2.0768631209527345 ≤ C9 0 3 ∧ C9 0 3 ≤ 2.0768631211602579 := by
  have hE := Eb_0_3
  have hP := Xb_B72_0
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C6_15_0 : 1.3222665150405355 ≤ C6 0 15 ∧ C6 0 15 ≤ 1.3222665152448618 := by
  have hE := Eb_0_15
  have hP := Xb_C9_3_0
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C6_16_0 : 1.3083119285364614 ≤ C6 0 16 ∧ C6 0 16 ≤ 1.3083119287361364 := by
  have hE := Eb_0_16
  have hP := Xb_C9_3_0
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C3_31_0 : 0.98196726935089768 ≤ C3 0 31 ∧ C3 0 31 ≤ 0.98196726937225790 := by
  have hE := Eb_0_31
  have hP := Xb_C6_16_0
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C3_32_0 : 0.98138471201815602 ≤ C3 0 32 ∧ C3 0 32 ≤ 0.98138471203858389 := by
  have hE := Eb_0_32
  have hP := Xb_C6_16_0
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
