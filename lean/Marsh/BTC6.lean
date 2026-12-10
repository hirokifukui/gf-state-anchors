import Marsh.BTCore

open Real

namespace Marsh.P16

lemma kkb_6 : kk 6 = log 2 / (543/10) := by simp [kk, ht]
lemma Eb_6_2 : 0.97479285896176523 ≤ exp (-(kk 6 * 2)) ∧ exp (-(kk 6 * 2)) ≤ 0.97479285897971723 := by
  rw [kkb_6, show log 2 / (543/10) * 2 = log 2 * (2 / (543/10)) by ring]
  exact ⟨exp_neg_lower (2 / (543/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.97479285896176523 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (2 / (543/10)) (by norm_num) 1 (by norm_num) 10 0.97479285897971723 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_6_3 : 0.96242857404945629 ≤ exp (-(kk 6 * 3)) ∧ exp (-(kk 6 * 3)) ≤ 0.96242857407604272 := by
  rw [kkb_6, show log 2 / (543/10) * 3 = log 2 * (3 / (543/10)) by ring]
  exact ⟨exp_neg_lower (3 / (543/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.96242857404945629 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / (543/10)) (by norm_num) 1 (by norm_num) 10 0.96242857407604272 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_6_6 : 0.92626876014686977 ≤ exp (-(kk 6 * 6)) ∧ exp (-(kk 6 * 6)) ≤ 0.92626876019804485 := by
  rw [kkb_6, show log 2 / (543/10) * 6 = log 2 * (6 / (543/10)) by ring]
  exact ⟨exp_neg_lower (6 / (543/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.92626876014686977 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (6 / (543/10)) (by norm_num) 1 (by norm_num) 10 0.92626876019804485 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_6_7 : 0.91451995551567349 ≤ exp (-(kk 6 * 7)) ∧ exp (-(kk 6 * 7)) ≤ 0.91451995557462046 := by
  rw [kkb_6, show log 2 / (543/10) * 7 = log 2 * (7 / (543/10)) by ring]
  exact ⟨exp_neg_lower (7 / (543/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.91451995551567349 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (7 / (543/10)) (by norm_num) 1 (by norm_num) 10 0.91451995557462046 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_6_15 : 0.82573851632776649 ≤ exp (-(kk 6 * 15)) ∧ exp (-(kk 6 * 15)) ≤ 0.82573851644183247 := by
  rw [kkb_6, show log 2 / (543/10) * 15 = log 2 * (15 / (543/10)) by ring]
  exact ⟨exp_neg_lower (15 / (543/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.82573851632776649 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (15 / (543/10)) (by norm_num) 1 (by norm_num) 10 0.82573851644183247 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_6_16 : 0.81526483857655814 ≤ exp (-(kk 6 * 16)) ∧ exp (-(kk 6 * 16)) ≤ 0.81526483869669628 := by
  rw [kkb_6, show log 2 / (543/10) * 16 = log 2 * (16 / (543/10)) by ring]
  exact ⟨exp_neg_lower (16 / (543/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.81526483857655814 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (16 / (543/10)) (by norm_num) 1 (by norm_num) 10 0.81526483869669628 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_6_29 : 0.69060372368444526 ≤ exp (-(kk 6 * 29)) ∧ exp (-(kk 6 * 29)) ≤ 0.69060372387584816 := by
  rw [kkb_6, show log 2 / (543/10) * 29 = log 2 * (29 / (543/10)) by ring]
  exact ⟨exp_neg_lower (29 / (543/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.69060372368444526 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (29 / (543/10)) (by norm_num) 1 (by norm_num) 10 0.69060372387584816 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_6_30 : 0.68184409734662618 ≤ exp (-(kk 6 * 30)) ∧ exp (-(kk 6 * 30)) ≤ 0.68184409754454115 := by
  rw [kkb_6, show log 2 / (543/10) * 30 = log 2 * (30 / (543/10)) by ring]
  exact ⟨exp_neg_lower (30 / (543/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.68184409734662618 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (30 / (543/10)) (by norm_num) 1 (by norm_num) 10 0.68184409754454115 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_6_31 : 0.67319557821966702 ≤ exp (-(kk 6 * 31)) ∧ exp (-(kk 6 * 31)) ≤ 0.67319557842476708 := by
  rw [kkb_6, show log 2 / (543/10) * 31 = log 2 * (31 / (543/10)) by ring]
  exact ⟨exp_neg_lower (31 / (543/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.67319557821966702 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (31 / (543/10)) (by norm_num) 1 (by norm_num) 10 0.67319557842476708 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_6_32 : 0.66465675701829510 ≤ exp (-(kk 6 * 32)) ∧ exp (-(kk 6 * 32)) ≤ 0.66465675723146371 := by
  rw [kkb_6, show log 2 / (543/10) * 32 = log 2 * (32 / (543/10)) by ring]
  exact ⟨exp_neg_lower (32 / (543/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.66465675701829510 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (32 / (543/10)) (by norm_num) 1 (by norm_num) 10 0.66465675723146371 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_6_71 : 0.40400620467103187 ≤ exp (-(kk 6 * 71)) ∧ exp (-(kk 6 * 71)) ≤ 0.40400620499201785 := by
  rw [kkb_6, show log 2 / (543/10) * 71 = log 2 * (71 / (543/10)) by ring]
  exact ⟨exp_neg_lower (71 / (543/10)) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.40400620467103187 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (71 / (543/10)) (by norm_num) 2 (by norm_num) 10 0.40400620499201785 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_6_72 : 0.39888178487728797 ≤ exp (-(kk 6 * 72)) ∧ exp (-(kk 6 * 72)) ≤ 0.39888178520589156 := by
  rw [kkb_6, show log 2 / (543/10) * 72 = log 2 * (72 / (543/10)) by ring]
  exact ⟨exp_neg_lower (72 / (543/10)) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.39888178487728797 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (72 / (543/10)) (by norm_num) 2 (by norm_num) 10 0.39888178520589156 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Xb_B71_6 : 1.7292207059182423 ≤ B71 6 ∧ B71 6 ≤ 1.7292207064507582 := by
  have hE := Eb_6_71
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B71
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A9_6_6 : 1.7087415808070885 ≤ A9 6 6 ∧ A9 6 6 ≤ 1.7087415813145555 := by
  have hE := Eb_6_6
  have hP := Xb_B71_6
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A9_7_6 : 1.7054783067806644 ≤ A9 6 7 ∧ A9 6 7 ≤ 1.7054783072840336 := by
  have hE := Eb_6_7
  have hP := Xb_B71_6
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A6_15_6 : 1.6199139479612236 ≤ A6 6 15 ∧ A6 6 15 ≤ 1.6199139484328827 := by
  have hE := Eb_6_15
  have hP := Xb_A9_7_6
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A6_16_6 : 1.6147712537618032 ≤ A6 6 16 ∧ A6 6 16 ≤ 1.6147712542311717 := by
  have hE := Eb_6_16
  have hP := Xb_A9_7_6
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A3_29_6 : 1.4175916907678379 ≤ A3 6 29 ∧ A3 6 29 ≤ 1.4175916912139675 := by
  have hE := Eb_6_29
  have hP := Xb_A6_16_6
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A3_30_6 : 1.4120091436413818 ≤ A3 6 30 ∧ A3 6 30 ≤ 1.4120091440875501 := by
  have hE := Eb_6_30
  have hP := Xb_A6_16_6
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_B72_6 : 1.7377221183434259 ≤ B72 6 ∧ B72 6 ≤ 1.7377221188885793 := by
  have hE := Eb_6_72
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B72
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C9_2_6 : 1.7305064452024265 ≤ C9 6 2 ∧ C9 6 2 ≤ 1.7305064457389771 := by
  have hE := Eb_6_2
  have hP := Xb_B72_6
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C9_3_6 : 1.7269671053616217 ≤ C9 6 3 ∧ C9 6 3 ≤ 1.7269671058939035 := by
  have hE := Eb_6_3
  have hP := Xb_B72_6
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C6_15_6 : 1.6376580766191295 ≤ C6 6 15 ∧ C6 6 15 ≤ 1.6376580771171140 := by
  have hE := Eb_6_15
  have hP := Xb_C9_3_6
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C6_16_6 : 1.6322903156681115 ≤ C6 6 16 ∧ C6 6 16 ≤ 1.6322903161636330 := by
  have hE := Eb_6_16
  have hP := Xb_C9_3_6
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C3_31_6 : 1.4182911606229138 ≤ C3 6 31 ∧ C3 6 31 ≤ 1.4182911610908011 := by
  have hE := Eb_6_31
  have hP := Xb_C6_16_6
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C3_32_6 : 1.4126997414119343 ≤ C3 6 32 ∧ C3 6 32 ≤ 1.4126997418808739 := by
  have hE := Eb_6_32
  have hP := Xb_C6_16_6
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
