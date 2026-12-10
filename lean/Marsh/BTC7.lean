import Marsh.BTCore

open Real

namespace Marsh.P16

lemma kkb_7 : kk 7 = log 2 / 77 := by simp [kk, ht]
lemma Eb_7_2 : 0.98215727768375102 ≤ exp (-(kk 7 * 2)) ∧ exp (-(kk 7 * 2)) ≤ 0.98215727769650632 := by
  rw [kkb_7, show log 2 / 77 * 2 = log 2 * (2 / 77) by ring]
  exact ⟨exp_neg_lower (2 / 77) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98215727768375102 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (2 / 77) (by norm_num) 1 (by norm_num) 10 0.98215727769650632 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_7_3 : 0.97335565997853933 ≤ exp (-(kk 7 * 3)) ∧ exp (-(kk 7 * 3)) ≤ 0.97335565999750082 := by
  rw [kkb_7, show log 2 / 77 * 3 = log 2 * (3 / 77) by ring]
  exact ⟨exp_neg_lower (3 / 77) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.97335565997853933 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / 77) (by norm_num) 1 (by norm_num) 10 0.97335565999750082 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_7_6 : 0.94742124081225788 ≤ exp (-(kk 7 * 6)) ∧ exp (-(kk 7 * 6)) ≤ 0.94742124084917041 := by
  rw [kkb_7, show log 2 / 77 * 6 = log 2 * (6 / 77) by ring]
  exact ⟨exp_neg_lower (6 / 77) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.94742124081225788 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (6 / 77) (by norm_num) 1 (by norm_num) 10 0.94742124084917041 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_7_7 : 0.93893091064121591 ≤ exp (-(kk 7 * 7)) ∧ exp (-(kk 7 * 7)) ≤ 0.93893091068389460 := by
  rw [kkb_7, show log 2 / 77 * 7 = log 2 * (7 / 77) by ring]
  exact ⟨exp_neg_lower (7 / 77) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.93893091064121591 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (7 / 77) (by norm_num) 1 (by norm_num) 10 0.93893091068389460 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_7_15 : 0.87369086122763710 ≤ exp (-(kk 7 * 15)) ∧ exp (-(kk 7 * 15)) ≤ 0.87369086131273734 := by
  rw [kkb_7, show log 2 / 77 * 15 = log 2 * (15 / 77) by ring]
  exact ⟨exp_neg_lower (15 / 77) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.87369086122763710 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (15 / 77) (by norm_num) 1 (by norm_num) 10 0.87369086131273734 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_7_16 : 0.86586126699890202 ≤ exp (-(kk 7 * 16)) ∧ exp (-(kk 7 * 16)) ≤ 0.86586126708886252 := by
  rw [kkb_7, show log 2 / 77 * 16 = log 2 * (16 / 77) by ring]
  exact ⟨exp_neg_lower (16 / 77) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.86586126699890202 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (16 / 77) (by norm_num) 1 (by norm_num) 10 0.86586126708886252 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_7_29 : 0.77023822279459096 ≤ exp (-(kk 7 * 29)) ∧ exp (-(kk 7 * 29)) ≤ 0.77023822293990020 := by
  rw [kkb_7, show log 2 / 77 * 29 = log 2 * (29 / 77) by ring]
  exact ⟨exp_neg_lower (29 / 77) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.77023822279459096 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (29 / 77) (by norm_num) 1 (by norm_num) 10 0.77023822293990020 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_7_30 : 0.76333572099266549 ≤ exp (-(kk 7 * 30)) ∧ exp (-(kk 7 * 30)) ≤ 0.76333572114173170 := by
  rw [kkb_7, show log 2 / 77 * 30 = log 2 * (30 / 77) by ring]
  exact ⟨exp_neg_lower (30 / 77) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.76333572099266549 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (30 / 77) (by norm_num) 1 (by norm_num) 10 0.76333572114173170 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_7_31 : 0.75649507606789040 ≤ exp (-(kk 7 * 31)) ∧ exp (-(kk 7 * 31)) ≤ 0.75649507622066872 := by
  rw [kkb_7, show log 2 / 77 * 31 = log 2 * (31 / 77) by ring]
  exact ⟨exp_neg_lower (31 / 77) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.75649507606789040 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (31 / 77) (by norm_num) 1 (by norm_num) 10 0.75649507622066872 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_7_32 : 0.74971573368889943 ≤ exp (-(kk 7 * 32)) ∧ exp (-(kk 7 * 32)) ≤ 0.74971573384535483 := by
  rw [kkb_7, show log 2 / 77 * 32 = log 2 * (32 / 77) by ring]
  exact ⟨exp_neg_lower (32 / 77) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.74971573368889943 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (32 / 77) (by norm_num) 1 (by norm_num) 10 0.74971573384535483 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_7_71 : 0.52774835346856788 ≤ exp (-(kk 7 * 71)) ∧ exp (-(kk 7 * 71)) ≤ 0.52774835371446229 := by
  rw [kkb_7, show log 2 / 77 * 71 = log 2 * (71 / 77) by ring]
  exact ⟨exp_neg_lower (71 / 77) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.52774835346856788 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (71 / 77) (by norm_num) 2 (by norm_num) 10 0.52774835371446229 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_7_72 : 0.52301892839852015 ≤ exp (-(kk 7 * 72)) ∧ exp (-(kk 7 * 72)) ≤ 0.52301892864597809 := by
  rw [kkb_7, show log 2 / 77 * 72 = log 2 * (72 / 77) by ring]
  exact ⟨exp_neg_lower (72 / 77) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.52301892839852015 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (72 / 77) (by norm_num) 2 (by norm_num) 10 0.52301892864597809 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Xb_B71_7 : 1.5239324811877070 ≤ B71 7 ∧ B71 7 ≤ 1.5239324815956459 := by
  have hE := Eb_7_71
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B71
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A9_6_7 : 1.5201223361029146 ≤ A9 7 6 ∧ A9 7 6 ≤ 1.5201223364920796 := by
  have hE := Eb_7_6
  have hP := Xb_B71_7
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A9_7_7 : 1.5195070802416276 ≤ A9 7 7 ∧ A9 7 7 ≤ 1.5195070806277469 := by
  have hE := Eb_7_7
  have hP := Xb_B71_7
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A6_15_7 : 1.4809777304152551 ≤ A6 7 15 ∧ A6 7 15 ≤ 1.4809777307785631 := by
  have hE := Eb_7_15
  have hP := Xb_A9_7_7
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A6_16_7 : 1.4785893903634624 ≤ A6 7 16 ∧ A6 7 16 ≤ 1.4785893907252298 := by
  have hE := Eb_7_16
  have hP := Xb_A9_7_7
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A3_29_7 : 1.3634506193561305 ≤ A3 7 29 ∧ A3 7 29 ≤ 1.3634506197075954 := by
  have hE := Eb_7_29
  have hP := Xb_A6_16_7
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A3_30_7 : 1.3599916211536615 ≤ A3 7 30 ∧ A3 7 30 ≤ 1.3599916215045120 := by
  have hE := Eb_7_30
  have hP := Xb_A6_16_7
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_B72_7 : 1.5317785973763223 ≤ B72 7 ∧ B72 7 ≤ 1.5317785977868551 := by
  have hE := Eb_7_72
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B72
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C9_2_7 : 1.5303456198455621 ≤ C9 7 2 ∧ C9 7 2 ≤ 1.5303456202497944 := by
  have hE := Eb_7_2
  have hP := Xb_B72_7
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C9_3_7 : 1.5296387478681609 ≤ C9 7 3 ∧ C9 7 3 ≤ 1.5296387482692782 := by
  have hE := Eb_7_3
  have hP := Xb_B72_7
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C6_15_7 : 1.4898296758295531 ≤ C6 7 15 ∧ C6 7 15 ≤ 1.4898296762068270 := by
  have hE := Eb_7_15
  have hP := Xb_C9_3_7
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C6_16_7 : 1.4873620089313842 ≤ C6 7 16 ∧ C6 7 16 ≤ 1.4873620093070493 := by
  have hE := Eb_7_16
  have hP := Xb_C9_3_7
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C3_31_7 : 1.3632000635681851 ≤ C3 7 31 ∧ C3 7 31 ≤ 1.3632000639302749 := by
  have hE := Eb_7_31
  have hP := Xb_C6_16_7
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C3_32_7 : 1.3597433107253006 ≤ C3 7 32 ∧ C3 7 32 ≤ 1.3597433110867185 := by
  have hE := Eb_7_32
  have hP := Xb_C6_16_7
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
