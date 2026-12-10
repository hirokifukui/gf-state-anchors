import Marsh.BTCore

open Real

namespace Marsh.P16

lemma kkb_8 : kk 8 = log 2 / 109 := by simp [kk, ht]
lemma Eb_8_2 : 0.98736223885512924 ≤ exp (-(kk 8 * 2)) ∧ exp (-(kk 8 * 2)) ≤ 0.98736223886418762 := by
  rw [kkb_8, show log 2 / 109 * 2 = log 2 * (2 / 109) by ring]
  exact ⟨exp_neg_lower (2 / 109) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98736223885512924 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (2 / 109) (by norm_num) 1 (by norm_num) 10 0.98736223886418762 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_8_3 : 0.98110337741280916 ≤ exp (-(kk 8 * 3)) ∧ exp (-(kk 8 * 3)) ≤ 0.98110337742631059 := by
  rw [kkb_8, show log 2 / 109 * 3 = log 2 * (3 / 109) by ring]
  exact ⟨exp_neg_lower (3 / 109) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98110337741280916 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / 109) (by norm_num) 1 (by norm_num) 10 0.98110337742631059 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_8_6 : 0.96256383717082105 ≤ exp (-(kk 8 * 6)) ∧ exp (-(kk 8 * 6)) ≤ 0.96256383719731365 := by
  rw [kkb_8, show log 2 / 109 * 6 = log 2 * (6 / 109) by ring]
  exact ⟨exp_neg_lower (6 / 109) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.96256383717082105 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (6 / 109) (by norm_num) 1 (by norm_num) 10 0.96256383719731365 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_8_7 : 0.95646217209881492 ≤ exp (-(kk 8 * 7)) ∧ exp (-(kk 8 * 7)) ≤ 0.95646217212952702 := by
  rw [kkb_8, show log 2 / 109 * 7 = log 2 * (7 / 109) by ring]
  exact ⟨exp_neg_lower (7 / 109) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.95646217209881492 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (7 / 109) (by norm_num) 1 (by norm_num) 10 0.95646217212952702 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_8_15 : 0.90902086914251415 ≤ exp (-(kk 8 * 15)) ∧ exp (-(kk 8 * 15)) ≤ 0.90902086920506148 := by
  rw [kkb_8, show log 2 / 109 * 15 = log 2 * (15 / 109) by ring]
  exact ⟨exp_neg_lower (15 / 109) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.90902086914251415 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (15 / 109) (by norm_num) 1 (by norm_num) 10 0.90902086920506148 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_8_16 : 0.90325861143784700 ≤ exp (-(kk 8 * 16)) ∧ exp (-(kk 8 * 16)) ≤ 0.90325861150414125 := by
  rw [kkb_8, show log 2 / 109 * 16 = log 2 * (16 / 109) by ring]
  exact ⟨exp_neg_lower (16 / 109) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.90325861143784700 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (16 / 109) (by norm_num) 1 (by norm_num) 10 0.90325861150414125 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_8_29 : 0.83159036847687728 ≤ exp (-(kk 8 * 29)) ∧ exp (-(kk 8 * 29)) ≤ 0.83159036858751124 := by
  rw [kkb_8, show log 2 / 109 * 29 = log 2 * (29 / 109) by ring]
  exact ⟨exp_neg_lower (29 / 109) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.83159036847687728 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (29 / 109) (by norm_num) 1 (by norm_num) 10 0.83159036858751124 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_8_30 : 0.82631894053661085 ≤ exp (-(kk 8 * 30)) ∧ exp (-(kk 8 * 30)) ≤ 0.82631894065033769 := by
  rw [kkb_8, show log 2 / 109 * 30 = log 2 * (30 / 109) by ring]
  exact ⟨exp_neg_lower (30 / 109) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.82631894053661085 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (30 / 109) (by norm_num) 1 (by norm_num) 10 0.82631894065033769 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_8_31 : 0.82108092802969082 ≤ exp (-(kk 8 * 31)) ∧ exp (-(kk 8 * 31)) ≤ 0.82108092814646815 := by
  rw [kkb_8, show log 2 / 109 * 31 = log 2 * (31 / 109) by ring]
  exact ⟨exp_neg_lower (31 / 109) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.82108092802969082 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (31 / 109) (by norm_num) 1 (by norm_num) 10 0.82108092814646815 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_8_32 : 0.81587611913662567 ≤ exp (-(kk 8 * 32)) ∧ exp (-(kk 8 * 32)) ≤ 0.81587611925641188 := by
  rw [kkb_8, show log 2 / 109 * 32 = log 2 * (32 / 109) by ring]
  exact ⟨exp_neg_lower (32 / 109) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.81587611913662567 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (32 / 109) (by norm_num) 1 (by norm_num) 10 0.81587611925641188 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_8_71 : 0.63667271937011996 ≤ exp (-(kk 8 * 71)) ∧ exp (-(kk 8 * 71)) ≤ 0.63667271962073158 := by
  rw [kkb_8, show log 2 / 109 * 71 = log 2 * (71 / 109) by ring]
  exact ⟨exp_neg_lower (71 / 109) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.63667271937011996 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (71 / 109) (by norm_num) 1 (by norm_num) 10 0.63667271962073158 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_8_72 : 0.63263686892119885 ≤ exp (-(kk 8 * 72)) ∧ exp (-(kk 8 * 72)) ≤ 0.63263686917926257 := by
  rw [kkb_8, show log 2 / 109 * 72 = log 2 * (72 / 109) by ring]
  exact ⟨exp_neg_lower (72 / 109) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.63263686892119885 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (72 / 109) (by norm_num) 1 (by norm_num) 10 0.63263686917926257 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Xb_B71_8 : 1.3432269581492063 ≤ B71 8 ∧ B71 8 ≤ 1.3432269585649710 := by
  have hE := Eb_8_71
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B71
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A9_6_8 : 1.3472790499777021 ≤ A9 8 6 ∧ A9 8 6 ≤ 1.3472790503807699 := by
  have hE := Eb_8_6
  have hP := Xb_B71_8
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A9_7_8 : 1.3479394944599989 ≤ A9 8 7 ∧ A9 8 7 ≤ 1.3479394948609865 := by
  have hE := Eb_8_7
  have hP := Xb_B71_8
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A6_15_8 : 1.3357962829206476 ≤ A6 8 15 ∧ A6 8 15 ≤ 1.3357962832935021 := by
  have hE := Eb_8_15
  have hP := Xb_A9_7_8
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A6_16_8 : 1.3350271800110843 ≤ A6 8 16 ∧ A6 8 16 ≤ 1.3350271803821283 := by
  have hE := Eb_8_16
  have hP := Xb_A9_7_8
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A3_29_8 : 1.2748106018480761 ≤ A3 8 29 ∧ A3 8 29 ≤ 1.2748106021961911 := by
  have hE := Eb_8_29
  have hP := Xb_A6_16_8
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A3_30_8 : 1.2729257491248390 ≤ A3 8 30 ∧ A3 8 30 ≤ 1.2729257494721040 := by
  have hE := Eb_8_30
  have hP := Xb_A6_16_8
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_B72_8 : 1.3499224340316033 ≤ B72 8 ∧ B72 8 ≤ 1.3499224344597312 := by
  have hE := Eb_8_72
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B72
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C9_2_8 : 1.3512057300009516 ≤ C9 8 2 ∧ C9 8 2 ≤ 1.3512057304245888 := by
  have hE := Eb_8_2
  have hP := Xb_B72_8
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C9_3_8 : 1.3518412833691171 ≤ C9 8 3 ∧ C9 8 3 ≤ 1.3518412837905260 := by
  have hE := Eb_8_3
  have hP := Xb_B72_8
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C6_15_8 : 1.3393430904660248 ≤ C6 8 15 ∧ C6 8 15 ≤ 1.3393430908576868 := by
  have hE := Eb_8_15
  have hP := Xb_C9_3_8
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C6_16_8 : 1.3385515044432580 ≤ C6 8 16 ∧ C6 8 16 ≤ 1.3385515048330064 := by
  have hE := Eb_8_16
  have hP := Xb_C9_3_8
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C3_31_8 : 1.2739466000054112 ≤ C3 8 31 ∧ C3 8 31 ≤ 1.2739466003675928 := by
  have hE := Eb_8_31
  have hP := Xb_C6_16_8
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C3_32_8 : 1.2720672241655370 ≤ C3 8 32 ∧ C3 8 32 ≤ 1.2720672245267764 := by
  have hE := Eb_8_32
  have hP := Xb_C6_16_8
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
