import Marsh.BTCore

open Real

namespace Marsh.P16

lemma kkb_3 : kk 3 = log 2 / (37/2) := by simp [kk, ht]
lemma Eb_3_2 : 0.92780394901072248 ≤ exp (-(kk 3 * 2)) ∧ exp (-(kk 3 * 2)) ≤ 0.92780394906087405 := by
  rw [kkb_3, show log 2 / (37/2) * 2 = log 2 * (2 / (37/2)) by ring]
  exact ⟨exp_neg_lower (2 / (37/2)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.92780394901072248 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (2 / (37/2)) (by norm_num) 1 (by norm_num) 10 0.92780394906087405 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_3_3 : 0.89368470450870531 ≤ exp (-(kk 3 * 3)) ∧ exp (-(kk 3 * 3)) ≤ 0.89368470458116632 := by
  rw [kkb_3, show log 2 / (37/2) * 3 = log 2 * (3 / (37/2)) by ring]
  exact ⟨exp_neg_lower (3 / (37/2)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.89368470450870531 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / (37/2)) (by norm_num) 1 (by norm_num) 10 0.89368470458116632 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_3_6 : 0.79867235107280734 ≤ exp (-(kk 3 * 6)) ∧ exp (-(kk 3 * 6)) ≤ 0.79867235120238553 := by
  rw [kkb_3, show log 2 / (37/2) * 6 = log 2 * (6 / (37/2)) by ring]
  exact ⟨exp_neg_lower (6 / (37/2)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.79867235107280734 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (6 / (37/2)) (by norm_num) 1 (by norm_num) 10 0.79867235120238553 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_3_7 : 0.76930181729536100 ≤ exp (-(kk 3 * 7)) ∧ exp (-(kk 3 * 7)) ≤ 0.76930181744118088 := by
  rw [kkb_3, show log 2 / (37/2) * 7 = log 2 * (7 / (37/2)) by ring]
  exact ⟨exp_neg_lower (7 / (37/2)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.76930181729536100 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (7 / (37/2)) (by norm_num) 1 (by norm_num) 10 0.76930181744118088 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_3_15 : 0.57006138687766135 ≤ exp (-(kk 3 * 15)) ∧ exp (-(kk 3 * 15)) ≤ 0.57006138710956843 := by
  rw [kkb_3, show log 2 / (37/2) * 15 = log 2 * (15 / (37/2)) by ring]
  exact ⟨exp_neg_lower (15 / (37/2)) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.57006138687766135 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (15 / (37/2)) (by norm_num) 2 (by norm_num) 10 0.57006138710956843 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_3_16 : 0.54909783756229532 ≤ exp (-(kk 3 * 16)) ∧ exp (-(kk 3 * 16)) ≤ 0.54909783780118706 := by
  rw [kkb_3, show log 2 / (37/2) * 16 = log 2 * (16 / (37/2)) by ring]
  exact ⟨exp_neg_lower (16 / (37/2)) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.54909783756229532 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (16 / (37/2)) (by norm_num) 2 (by norm_num) 10 0.54909783780118706 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_3_29 : 0.33737674337953332 ≤ exp (-(kk 3 * 29)) ∧ exp (-(kk 3 * 29)) ≤ 0.33737674365225989 := by
  rw [kkb_3, show log 2 / (37/2) * 29 = log 2 * (29 / (37/2)) by ring]
  exact ⟨exp_neg_lower (29 / (37/2)) (by norm_num) 3 (by norm_num) 10 (by norm_num) 0.33737674337953332 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (29 / (37/2)) (by norm_num) 3 (by norm_num) 10 0.33737674365225989 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_3_30 : 0.32496998480829104 ≤ exp (-(kk 3 * 30)) ∧ exp (-(kk 3 * 30)) ≤ 0.32496998508285698 := by
  rw [kkb_3, show log 2 / (37/2) * 30 = log 2 * (30 / (37/2)) by ring]
  exact ⟨exp_neg_lower (30 / (37/2)) (by norm_num) 3 (by norm_num) 10 (by norm_num) 0.32496998480829104 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (30 / (37/2)) (by norm_num) 3 (by norm_num) 10 0.32496998508285698 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_3_31 : 0.31301947481152425 ≤ exp (-(kk 3 * 31)) ∧ exp (-(kk 3 * 31)) ≤ 0.31301947508840967 := by
  rw [kkb_3, show log 2 / (37/2) * 31 = log 2 * (31 / (37/2)) by ring]
  exact ⟨exp_neg_lower (31 / (37/2)) (by norm_num) 3 (by norm_num) 10 (by norm_num) 0.31301947481152425 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (31 / (37/2)) (by norm_num) 3 (by norm_num) 10 0.31301947508840967 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_3_32 : 0.30150843521460822 ≤ exp (-(kk 3 * 32)) ∧ exp (-(kk 3 * 32)) ≤ 0.30150843549448437 := by
  rw [kkb_3, show log 2 / (37/2) * 32 = log 2 * (32 / (37/2)) by ring]
  exact ⟨exp_neg_lower (32 / (37/2)) (by norm_num) 3 (by norm_num) 10 (by norm_num) 0.30150843521460822 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (32 / (37/2)) (by norm_num) 3 (by norm_num) 10 0.30150843549448437 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_3_71 : 0.069935179178447486 ≤ exp (-(kk 3 * 71)) ∧ exp (-(kk 3 * 71)) ≤ 0.069935179336610039 := by
  rw [kkb_3, show log 2 / (37/2) * 71 = log 2 * (71 / (37/2)) by ring]
  exact ⟨exp_neg_lower (71 / (37/2)) (by norm_num) 6 (by norm_num) 10 (by norm_num) 0.069935179178447486 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (71 / (37/2)) (by norm_num) 6 (by norm_num) 10 0.069935179336610039 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_3_72 : 0.067363369174432861 ≤ exp (-(kk 3 * 72)) ∧ exp (-(kk 3 * 72)) ≤ 0.067363369331899369 := by
  rw [kkb_3, show log 2 / (37/2) * 72 = log 2 * (72 / (37/2)) by ring]
  exact ⟨exp_neg_lower (72 / (37/2)) (by norm_num) 6 (by norm_num) 10 (by norm_num) 0.067363369174432861 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (72 / (37/2)) (by norm_num) 6 (by norm_num) 10 0.067363369331899369 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Xb_B71_3 : 2.2834445374805639 ≤ B71 3 ∧ B71 3 ≤ 2.2834445377429557 := by
  have hE := Eb_3_71
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B71
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A9_6_3 : 2.1159444558993666 ≤ A9 3 6 ∧ A9 3 6 ≤ 2.1159444562167379 := by
  have hE := Eb_3_6
  have hP := Xb_B71_3
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A9_7_3 : 2.0915088315327171 ≤ A9 3 7 ∧ A9 3 7 ≤ 2.0915088318558945 := by
  have hE := Eb_3_7
  have hP := Xb_B71_3
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A6_15_3 : 1.7144346828332649 ≤ A6 3 15 ∧ A6 3 15 ≤ 1.7144346832208881 := by
  have hE := Eb_3_15
  have hP := Xb_A9_7_3
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A6_16_3 : 1.6960487731462898 ≤ A6 3 16 ∧ A6 3 16 ≤ 1.6960487735332640 := by
  have hE := Eb_3_16
  have hP := Xb_A9_7_3
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A3_29_3 : 1.2198997784759858 ≤ A3 3 29 ∧ A3 3 29 ≤ 1.2198997788025183 := by
  have hE := Eb_3_29
  have hP := Xb_A6_16_3
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A3_30_3 : 1.2109845079028646 ≤ A3 3 30 ∧ A3 3 30 ≤ 1.2109845082259178 := by
  have hE := Eb_3_30
  have hP := Xb_A6_16_3
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_B72_3 : 2.2877111702783789 ≤ B72 3 ∧ B72 3 ≤ 2.2877111705396159 := by
  have hE := Eb_3_72
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B72
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C9_2_3 : 2.2273376435214749 ≤ C9 3 2 ∧ C9 3 2 ≤ 2.2273376438057907 := by
  have hE := Eb_3_2
  have hP := Xb_B72_3
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C9_3_3 : 2.1988056242123604 ≤ C9 3 3 ∧ C9 3 3 ≤ 2.1988056245064192 := by
  have hE := Eb_3_3
  have hP := Xb_B72_3
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C6_15_3 : 1.7756004412757472 ≤ C6 3 15 ∧ C6 3 15 ≤ 1.7756004416716540 := by
  have hE := Eb_3_15
  have hP := Xb_C9_3_3
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C6_16_3 : 1.7549652099840519 ≤ C6 3 16 ∧ C6 3 16 ≤ 1.7549652103806694 := by
  have hE := Eb_3_16
  have hP := Xb_C9_3_3
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C3_31_3 : 1.2208390813561081 ≤ C3 3 31 ∧ C3 3 31 ≤ 1.2208390816955351 := by
  have hE := Eb_3_31
  have hP := Xb_C6_16_3
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C3_32_3 : 1.2118892686744503 ≤ C3 3 32 ∧ C3 3 32 ≤ 1.2118892690116371 := by
  have hE := Eb_3_32
  have hP := Xb_C6_16_3
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
