import Marsh.BTCore

open Real

namespace Marsh.P16

lemma kkb_1 : kk 1 = log 2 / 8 := by simp [kk, ht]
lemma Eb_1_2 : 0.84089641520324886 ≤ exp (-(kk 1 * 2)) ∧ exp (-(kk 1 * 2)) ≤ 0.84089641530836615 := by
  rw [kkb_1, show log 2 / 8 * 2 = log 2 * (2 / 8) by ring]
  exact ⟨exp_neg_lower (2 / 8) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.84089641520324886 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (2 / 8) (by norm_num) 1 (by norm_num) 10 0.84089641530836615 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_1_3 : 0.77110541263453761 ≤ exp (-(kk 1 * 3)) ∧ exp (-(kk 1 * 3)) ≤ 0.77110541277937364 := by
  rw [kkb_1, show log 2 / 8 * 3 = log 2 * (3 / 8) by ring]
  exact ⟨exp_neg_lower (3 / 8) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.77110541263453761 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / 8) (by norm_num) 1 (by norm_num) 10 0.77110541277937364 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_1_6 : 0.59460355739428051 ≤ exp (-(kk 1 * 6)) ∧ exp (-(kk 1 * 6)) ≤ 0.59460355761764821 := by
  rw [kkb_1, show log 2 / 8 * 6 = log 2 * (6 / 8) by ring]
  exact ⟨exp_neg_lower (6 / 8) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.59460355739428051 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (6 / 8) (by norm_num) 2 (by norm_num) 10 0.59460355761764821 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_1_7 : 0.54525386621799475 ≤ exp (-(kk 1 * 7)) ∧ exp (-(kk 1 * 7)) ≤ 0.54525386645814876 := by
  rw [kkb_1, show log 2 / 8 * 7 = log 2 * (7 / 8) by ring]
  exact ⟨exp_neg_lower (7 / 8) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.54525386621799475 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (7 / 8) (by norm_num) 2 (by norm_num) 10 0.54525386645814876 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_1_15 : 0.27262693304159171 ≤ exp (-(kk 1 * 15)) ∧ exp (-(kk 1 * 15)) ≤ 0.27262693333461040 := by
  rw [kkb_1, show log 2 / 8 * 15 = log 2 * (15 / 8) by ring]
  exact ⟨exp_neg_lower (15 / 8) (by norm_num) 3 (by norm_num) 10 (by norm_num) 0.27262693304159171 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (15 / 8) (by norm_num) 3 (by norm_num) 10 0.27262693333461040 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_1_16 : 0.24999999987671751 ≤ exp (-(kk 1 * 16)) ∧ exp (-(kk 1 * 16)) ≤ 0.25000000019030129 := by
  rw [kkb_1, show log 2 / 8 * 16 = log 2 * (16 / 8) by ring]
  exact ⟨exp_neg_lower (16 / 8) (by norm_num) 3 (by norm_num) 10 (by norm_num) 0.24999999987671751 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (16 / 8) (by norm_num) 3 (by norm_num) 10 0.25000000019030129 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_1_29 : 0.081052472094270725 ≤ exp (-(kk 1 * 29)) ∧ exp (-(kk 1 * 29)) ≤ 0.081052472257266148 := by
  rw [kkb_1, show log 2 / 8 * 29 = log 2 * (29 / 8) by ring]
  exact ⟨exp_neg_lower (29 / 8) (by norm_num) 6 (by norm_num) 10 (by norm_num) 0.081052472094270725 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (29 / 8) (by norm_num) 6 (by norm_num) 10 0.081052472257266148 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_1_30 : 0.074325444619664531 ≤ exp (-(kk 1 * 30)) ∧ exp (-(kk 1 * 30)) ≤ 0.074325444779434104 := by
  rw [kkb_1, show log 2 / 8 * 30 = log 2 * (30 / 8) by ring]
  exact ⟨exp_neg_lower (30 / 8) (by norm_num) 6 (by norm_num) 10 (by norm_num) 0.074325444619664531 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (30 / 8) (by norm_num) 6 (by norm_num) 10 0.074325444779434104 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_1_31 : 0.068156733226834533 ≤ exp (-(kk 1 * 31)) ∧ exp (-(kk 1 * 31)) ≤ 0.068156733384493727 := by
  rw [kkb_1, show log 2 / 8 * 31 = log 2 * (31 / 8) by ring]
  exact ⟨exp_neg_lower (31 / 8) (by norm_num) 6 (by norm_num) 10 (by norm_num) 0.068156733226834533 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (31 / 8) (by norm_num) 6 (by norm_num) 10 0.068156733384493727 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_1_32 : 0.062499999938358758 ≤ exp (-(kk 1 * 32)) ∧ exp (-(kk 1 * 32)) ≤ 0.062500000095150643 := by
  rw [kkb_1, show log 2 / 8 * 32 = log 2 * (32 / 8) by ring]
  exact ⟨exp_neg_lower (32 / 8) (by norm_num) 6 (by norm_num) 10 (by norm_num) 0.062499999938358758 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (32 / 8) (by norm_num) 6 (by norm_num) 10 0.062500000095150643 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_1_71 : 0.0021298979106763278 ≤ exp (-(kk 1 * 71)) ∧ exp (-(kk 1 * 71)) ≤ 0.0021298979230716674 := by
  rw [kkb_1, show log 2 / 8 * 71 = log 2 * (71 / 8) by ring]
  exact ⟨exp_neg_lower (71 / 8) (by norm_num) 13 (by norm_num) 10 (by norm_num) 0.0021298979106763278 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (71 / 8) (by norm_num) 13 (by norm_num) 10 0.0021298979230716674 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_1_72 : 0.0019531249956273002 ≤ exp (-(kk 1 * 72)) ∧ exp (-(kk 1 * 72)) ≤ 0.0019531250075005721 := by
  rw [kkb_1, show log 2 / 8 * 72 = log 2 * (72 / 8) by ring]
  exact ⟨exp_neg_lower (72 / 8) (by norm_num) 13 (by norm_num) 10 (by norm_num) 0.0019531249956273002 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (72 / 8) (by norm_num) 13 (by norm_num) 10 0.0019531250075005721 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Xb_B71_1 : 2.3959334993456241 ≤ B71 1 ∧ B71 1 ≤ 2.3959334993661880 := by
  have hE := Eb_1_71
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B71
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A9_6_1 : 2.0130501403506309 ≤ A9 1 6 ∧ A9 1 6 ≤ 2.0130501405738217 := by
  have hE := Eb_1_6
  have hP := Xb_B71_1
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A9_7_1 : 1.9664410102815767 ≤ A9 1 7 ∧ A9 1 7 ≤ 1.9664410105196068 := by
  have hE := Eb_1_7
  have hP := Xb_B71_1
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A6_15_1 : 1.4194753681500526 ≤ A6 1 15 ∧ A6 1 15 ≤ 1.4194753684352885 := by
  have hE := Eb_1_15
  have hP := Xb_A9_7_1
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A6_16_1 : 1.4024605024776889 ≤ A6 1 16 ∧ A6 1 16 ≤ 1.4024605027730034 := by
  have hE := Eb_1_16
  have hP := Xb_A9_7_1
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A3_29_1 : 1.0119137739998192 ≤ A3 1 29 ∧ A3 1 29 ≤ 1.0119137740930273 := by
  have hE := Eb_1_29
  have hP := Xb_A6_16_1
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A3_30_1 : 1.0090548310321227 ≤ A3 1 30 ∧ A3 1 30 ≤ 1.0090548311219732 := by
  have hE := Eb_1_30
  have hP := Xb_A6_16_1
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_B72_1 : 2.3962267656125565 ≤ B72 1 ∧ B72 1 ≤ 2.3962267656322544 := by
  have hE := Eb_1_72
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B72
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C9_2_1 : 2.2459121001318603 ≤ C9 1 2 ∧ C9 1 2 ≤ 2.2459121002477349 := by
  have hE := Eb_1_2
  have hP := Xb_B72_1
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C9_3_1 : 2.1799763689031794 ≤ C9 1 3 ∧ C9 1 3 ≤ 2.1799763690552039 := by
  have hE := Eb_1_3
  have hP := Xb_B72_1
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C6_15_1 : 1.4776908580669965 ≤ C6 1 15 ∧ C6 1 15 ≤ 1.4776908583913549 := by
  have hE := Eb_1_15
  have hP := Xb_C9_3_1
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C6_16_1 : 1.4558443421067644 ≤ C6 1 16 ∧ C6 1 16 ≤ 1.4558443424475387 := by
  have hE := Eb_1_16
  have hP := Xb_C9_3_1
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C3_31_1 : 1.0100716368877328 ≤ C3 1 31 ∧ C3 1 31 ≤ 1.0100716369863796 := by
  have hE := Eb_1_31
  have hP := Xb_C6_16_1
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C3_32_1 : 1.0073655838521850 ≤ C3 1 32 ∧ C3 1 32 ≤ 1.0073655839484891 := by
  have hE := Eb_1_32
  have hP := Xb_C6_16_1
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
