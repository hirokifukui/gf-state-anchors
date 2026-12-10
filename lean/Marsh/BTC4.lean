import Marsh.BTCore

open Real

namespace Marsh.P16

lemma kkb_4 : kk 4 = log 2 / 27 := by simp [kk, ht]
lemma Eb_4_2 : 0.94995160706670710 ≤ exp (-(kk 4 * 2)) ∧ exp (-(kk 4 * 2)) ≤ 0.94995160710189050 := by
  rw [kkb_4, show log 2 / 27 * 2 = log 2 * (2 / 27) by ring]
  exact ⟨exp_neg_lower (2 / 27) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.94995160706670710 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (2 / 27) (by norm_num) 1 (by norm_num) 10 0.94995160710189050 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_4_3 : 0.92587471226259481 ≤ exp (-(kk 4 * 3)) ∧ exp (-(kk 4 * 3)) ≤ 0.92587471231403230 := by
  rw [kkb_4, show log 2 / 27 * 3 = log 2 * (3 / 27) by ring]
  exact ⟨exp_neg_lower (3 / 27) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.92587471226259481 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / 27) (by norm_num) 1 (by norm_num) 10 0.92587471231403230 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_4_6 : 0.85724398280734260 ≤ exp (-(kk 4 * 6)) ∧ exp (-(kk 4 * 6)) ≤ 0.85724398290259361 := by
  rw [kkb_4, show log 2 / 27 * 6 = log 2 * (6 / 27) by ring]
  exact ⟨exp_neg_lower (6 / 27) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.85724398280734260 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (6 / 27) (by norm_num) 1 (by norm_num) 10 0.85724398290259361 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_4_7 : 0.83551679897821761 ≤ exp (-(kk 4 * 7)) ∧ exp (-(kk 4 * 7)) ≤ 0.83551679908653279 := by
  rw [kkb_4, show log 2 / 27 * 7 = log 2 * (7 / 27) by ring]
  exact ⟨exp_neg_lower (7 / 27) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.83551679897821761 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (7 / 27) (by norm_num) 1 (by norm_num) 10 0.83551679908653279 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_4_15 : 0.68039499999586456 ≤ exp (-(kk 4 * 15)) ∧ exp (-(kk 4 * 15)) ≤ 0.68039500019492511 := by
  rw [kkb_4, show log 2 / 27 * 15 = log 2 * (15 / 27) by ring]
  exact ⟨exp_neg_lower (15 / 27) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.68039499999586456 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (15 / 27) (by norm_num) 1 (by norm_num) 10 0.68039500019492511 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_4_16 : 0.66315012276348271 ≤ exp (-(kk 4 * 16)) ∧ exp (-(kk 4 * 16)) ≤ 0.66315012297819676 := by
  rw [kkb_4, show log 2 / 27 * 16 = log 2 * (16 / 27) by ring]
  exact ⟨exp_neg_lower (16 / 27) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.66315012276348271 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (16 / 27) (by norm_num) 1 (by norm_num) 10 0.66315012297819676 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_4_29 : 0.47497580341873357 ≤ exp (-(kk 4 * 29)) ∧ exp (-(kk 4 * 29)) ≤ 0.47497580368395145 := by
  rw [kkb_4, show log 2 / 27 * 29 = log 2 * (29 / 27) by ring]
  exact ⟨exp_neg_lower (29 / 27) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.47497580341873357 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (29 / 27) (by norm_num) 2 (by norm_num) 10 0.47497580368395145 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_4_30 : 0.46293735601937254 ≤ exp (-(kk 4 * 30)) ∧ exp (-(kk 4 * 30)) ≤ 0.46293735629025214 := by
  rw [kkb_4, show log 2 / 27 * 30 = log 2 * (30 / 27) by ring]
  exact ⟨exp_neg_lower (30 / 27) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.46293735601937254 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (30 / 27) (by norm_num) 2 (by norm_num) 10 0.46293735629025214 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_4_31 : 0.45120402777495557 ≤ exp (-(kk 4 * 31)) ∧ exp (-(kk 4 * 31)) ≤ 0.45120402805226756 := by
  rw [kkb_4, show log 2 / 27 * 31 = log 2 * (31 / 27) by ring]
  exact ⟨exp_neg_lower (31 / 27) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.45120402777495557 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (31 / 27) (by norm_num) 2 (by norm_num) 10 0.45120402805226756 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_4_32 : 0.43976808532122219 ≤ exp (-(kk 4 * 32)) ∧ exp (-(kk 4 * 32)) ≤ 0.43976808560599748 := by
  rw [kkb_4, show log 2 / 27 * 32 = log 2 * (32 / 27) by ring]
  exact ⟨exp_neg_lower (32 / 27) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.43976808532122219 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (32 / 27) (by norm_num) 2 (by norm_num) 10 0.43976808560599748 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_4_71 : 0.16158558084163355 ≤ exp (-(kk 4 * 71)) ∧ exp (-(kk 4 * 71)) ≤ 0.16158558110203921 := by
  rw [kkb_4, show log 2 / 27 * 71 = log 2 * (71 / 27) by ring]
  exact ⟨exp_neg_lower (71 / 27) (by norm_num) 4 (by norm_num) 10 (by norm_num) 0.16158558084163355 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (71 / 27) (by norm_num) 4 (by norm_num) 10 0.16158558110203921 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_4_72 : 0.15749013113330834 ≤ exp (-(kk 4 * 72)) ∧ exp (-(kk 4 * 72)) ≤ 0.15749013139670221 := by
  rw [kkb_4, show log 2 / 27 * 72 = log 2 * (72 / 27) by ring]
  exact ⟨exp_neg_lower (72 / 27) (by norm_num) 4 (by norm_num) 10 (by norm_num) 0.15749013113330834 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (72 / 27) (by norm_num) 4 (by norm_num) 10 0.15749013139670221 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Xb_B71_4 : 2.1313965209517169 ≤ B71 4 ∧ B71 4 ≤ 2.1313965213837300 := by
  have hE := Eb_4_71
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B71
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A9_6_4 : 2.0343324905689382 ≤ A9 4 6 ∧ A9 4 6 ≤ 2.0343324910040429 := by
  have hE := Eb_4_6
  have hP := Xb_B71_4
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A9_7_4 : 2.0195595368763714 ≤ A9 4 7 ∧ A9 4 7 ≤ 2.0195595373109724 := by
  have hE := Eb_4_7
  have hP := Xb_B71_4
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A6_15_4 : 1.7622479366246693 ≤ A6 4 15 ∧ A6 4 15 ≤ 1.7622479370806319 := by
  have hE := Eb_4_15
  have hP := Xb_A9_7_4
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A6_16_4 : 1.7483642146655294 ≤ A6 4 16 ∧ A6 4 16 ≤ 1.7483642151265999 := by
  have hE := Eb_4_16
  have hP := Xb_A9_7_4
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A3_29_4 : 1.3436245238890237 ≤ A3 4 29 ∧ A3 4 29 ≤ 1.3436245243124769 := by
  have hE := Eb_4_29
  have hP := Xb_A6_16_4
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A3_30_4 : 1.3343441183199588 ≤ A3 4 30 ∧ A3 4 30 ≤ 1.3343441187422260 := by
  have hE := Eb_4_30
  have hP := Xb_A6_16_4
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_B72_4 : 2.1381908720128710 ≤ B72 4 ∧ B72 4 ≤ 2.1381908724498415 := by
  have hE := Eb_4_72
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B72
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C9_2_4 : 2.1038214458296984 ≤ C9 4 2 ∧ C9 4 2 ≤ 2.1038214462689606 := by
  have hE := Eb_4_2
  have hP := Xb_B72_4
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C9_3_4 : 2.0872872674037719 ≤ C9 4 3 ∧ C9 4 3 ≤ 2.0872872678436753 := by
  have hE := Eb_4_3
  have hP := Xb_B72_4
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C6_15_4 : 1.8083295458365798 ≤ C6 4 15 ∧ C6 4 15 ≤ 1.8083295463096321 := by
  have hE := Eb_4_15
  have hP := Xb_C9_3_4
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C6_16_4 : 1.7932778674792671 ≤ C6 4 16 ∧ C6 4 16 ≤ 1.7932778679583960 := by
  have hE := Eb_4_16
  have hP := Xb_C9_3_4
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C3_31_4 : 1.3455641493092258 ≤ C3 4 31 ∧ C3 4 31 ≤ 1.3455641497516449 := by
  have hE := Eb_4_31
  have hP := Xb_C6_16_4
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C3_32_4 : 1.3362345831756026 ≤ C3 4 32 ∧ C3 4 32 ≤ 1.3362345836186310 := by
  have hE := Eb_4_32
  have hP := Xb_C6_16_4
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
