import Marsh.BTCore

open Real

namespace Marsh.P16

lemma kkb_12 : kk 12 = log 2 / 305 := by simp [kk, ht]
lemma Eb_12_2 : 0.99546508649876712 ≤ exp (-(kk 12 * 2)) ∧ exp (-(kk 12 * 2)) ≤ 0.99546508650203095 := by
  rw [kkb_12, show log 2 / 305 * 2 = log 2 * (2 / 305) by ring]
  exact ⟨exp_neg_lower (2 / 305) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99546508649876712 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (2 / 305) (by norm_num) 1 (by norm_num) 10 0.99546508650203095 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_12_3 : 0.99320534762716554 ≤ exp (-(kk 12 * 3)) ∧ exp (-(kk 12 * 3)) ≤ 0.99320534763205016 := by
  rw [kkb_12, show log 2 / 305 * 3 = log 2 * (3 / 305) by ring]
  exact ⟨exp_neg_lower (3 / 305) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99320534762716554 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / 305) (by norm_num) 1 (by norm_num) 10 0.99320534763205016 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_12_6 : 0.98645686255519874 ≤ exp (-(kk 12 * 6)) ∧ exp (-(kk 12 * 6)) ≤ 0.98645686256490161 := by
  rw [kkb_12, show log 2 / 305 * 6 = log 2 * (6 / 305) by ring]
  exact ⟨exp_neg_lower (6 / 305) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98645686255519874 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (6 / 305) (by norm_num) 1 (by norm_num) 10 0.98645686256490161 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_12_7 : 0.98421757265170811 ≤ exp (-(kk 12 * 7)) ∧ exp (-(kk 12 * 7)) ≤ 0.98421757266300242 := by
  rw [kkb_12, show log 2 / 305 * 7 = log 2 * (7 / 305) by ring]
  exact ⟨exp_neg_lower (7 / 305) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98421757265170811 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (7 / 305) (by norm_num) 1 (by norm_num) 10 0.98421757266300242 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_12_15 : 0.96648528487951657 ≤ exp (-(kk 12 * 15)) ∧ exp (-(kk 12 * 15)) ≤ 0.96648528490328261 := by
  rw [kkb_12, show log 2 / 305 * 15 = log 2 * (15 / 305) by ring]
  exact ⟨exp_neg_lower (15 / 305) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.96648528487951657 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (15 / 305) (by norm_num) 1 (by norm_num) 10 0.96648528490328261 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_12_16 : 0.96429133112192702 ≤ exp (-(kk 12 * 16)) ∧ exp (-(kk 12 * 16)) ≤ 0.96429133114721992 := by
  rw [kkb_12, show log 2 / 305 * 16 = log 2 * (16 / 305) by ring]
  exact ⟨exp_neg_lower (16 / 305) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.96429133112192702 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (16 / 305) (by norm_num) 1 (by norm_num) 10 0.96429133114721992 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_12_29 : 0.93621905429566075 ≤ exp (-(kk 12 * 29)) ∧ exp (-(kk 12 * 29)) ≤ 0.93621905434016954 := by
  rw [kkb_12, show log 2 / 305 * 29 = log 2 * (29 / 305) by ring]
  exact ⟨exp_neg_lower (29 / 305) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.93621905429566075 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (29 / 305) (by norm_num) 1 (by norm_num) 10 0.93621905434016954 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_12_30 : 0.93409380588864030 ≤ exp (-(kk 12 * 30)) ∧ exp (-(kk 12 * 30)) ≤ 0.93409380593457935 := by
  rw [kkb_12, show log 2 / 305 * 30 = log 2 * (30 / 305) by ring]
  exact ⟨exp_neg_lower (30 / 305) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.93409380588864030 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (30 / 305) (by norm_num) 1 (by norm_num) 10 0.93409380593457935 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_12_31 : 0.93197338186622389 ≤ exp (-(kk 12 * 31)) ∧ exp (-(kk 12 * 31)) ≤ 0.93197338191358648 := by
  rw [kkb_12, show log 2 / 305 * 31 = log 2 * (31 / 305) by ring]
  exact ⟨exp_neg_lower (31 / 305) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.93197338186622389 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (31 / 305) (by norm_num) 1 (by norm_num) 10 0.93197338191358648 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_12_32 : 0.92985777127689791 ≤ exp (-(kk 12 * 32)) ∧ exp (-(kk 12 * 32)) ≤ 0.92985777132567734 := by
  rw [kkb_12, show log 2 / 305 * 32 = log 2 * (32 / 305) by ring]
  exact ⟨exp_neg_lower (32 / 305) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.92985777127689791 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (32 / 305) (by norm_num) 1 (by norm_num) 10 0.92985777132567734 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_12_71 : 0.85098942824018897 ≤ exp (-(kk 12 * 71)) ∧ exp (-(kk 12 * 71)) ≤ 0.85098942833924119 := by
  rw [kkb_12, show log 2 / 305 * 71 = log 2 * (71 / 305) by ring]
  exact ⟨exp_neg_lower (71 / 305) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.85098942824018897 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (71 / 305) (by norm_num) 1 (by norm_num) 10 0.85098942833924119 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_12_72 : 0.84905765392042856 ≤ exp (-(kk 12 * 72)) ∧ exp (-(kk 12 * 72)) ≤ 0.84905765402064822 := by
  rw [kkb_12, show log 2 / 305 * 72 = log 2 * (72 / 305) by ring]
  exact ⟨exp_neg_lower (72 / 305) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.84905765392042856 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (72 / 305) (by norm_num) 1 (by norm_num) 10 0.84905765402064822 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Xb_B71_12 : 0.98767553838519886 ≤ B71 12 ∧ B71 12 ≤ 0.98767553854952650 := by
  have hE := Eb_12_71
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B71
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A9_6_12 : 0.99395672989107327 ≤ A9 12 6 ∧ A9 12 6 ≤ 0.99395673005767551 := by
  have hE := Eb_12_6
  have hP := Xb_B71_12
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A9_7_12 : 0.99499529342765436 ≤ A9 12 7 ∧ A9 12 7 ≤ 0.99499529359462672 := by
  have hE := Eb_12_7
  have hP := Xb_B71_12
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A6_15_12 : 1.0023508251452168 ≤ A6 12 15 ∧ A6 12 15 ≤ 1.0023508253118092 := by
  have hE := Eb_12_15
  have hP := Xb_A9_7_12
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A6_16_12 : 1.0028323359202007 ≤ A6 12 16 ∧ A6 12 16 ≤ 1.0028323360867619 := by
  have hE := Eb_12_16
  have hP := Xb_A9_7_12
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A3_29_12 : 1.0012145108071020 ≤ A3 12 29 ∧ A3 12 29 ≤ 1.0012145109641689 := by
  have hE := Eb_12_29
  have hP := Xb_A6_16_12
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A3_30_12 : 1.0011606031673441 ≤ A3 12 30 ∧ A3 12 30 ≤ 1.0011606033240932 := by
  have hE := Eb_12_30
  have hP := Xb_A6_16_12
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_B72_12 : 0.99088035197974460 ≤ B72 12 ∧ B72 12 ≤ 0.99088035214600902 := by
  have hE := Eb_12_72
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B72
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C9_2_12 : 0.99296907258683597 ≤ C9 12 2 ∧ C9 12 2 ≤ 0.99296907275384968 := by
  have hE := Eb_12_2
  have hP := Xb_B72_12
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C9_3_12 : 0.99400987813836150 ≤ C9 12 3 ∧ C9 12 3 ≤ 0.99400987830574601 := by
  have hE := Eb_12_3
  have hP := Xb_B72_12
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C6_15_12 : 1.0013984357685966 ≤ C6 12 15 ∧ C6 12 15 ≤ 1.0013984359356107 := by
  have hE := Eb_12_15
  have hP := Xb_C9_3_12
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C6_16_12 : 1.0018821084991557 ≤ C6 12 16 ∧ C6 12 16 ≤ 1.0018821086661392 := by
  have hE := Eb_12_16
  have hP := Xb_C9_3_12
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C3_31_12 : 1.0002212312365889 ≤ C3 12 31 ∧ C3 12 31 ≤ 1.0002212313933695 := by
  have hE := Eb_12_31
  have hP := Xb_C6_16_12
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C3_32_12 : 1.0001695783745085 ≤ C3 12 32 ∧ C3 12 32 ≤ 1.0001695785309705 := by
  have hE := Eb_12_32
  have hP := Xb_C6_16_12
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
