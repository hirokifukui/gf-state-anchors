import Marsh.BTCore

open Real

namespace Marsh.P16

lemma kkb_15 : kk 15 = log 2 / 635 := by simp [kk, ht]
lemma Eb_15_2 : 0.99781924059155464 ≤ exp (-(kk 15 * 2)) ∧ exp (-(kk 15 * 2)) ≤ 0.99781924059312602 := by
  rw [kkb_15, show log 2 / 635 * 2 = log 2 * (2 / 635) by ring]
  exact ⟨exp_neg_lower (2 / 635) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99781924059155464 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (2 / 635) (by norm_num) 1 (by norm_num) 10 0.99781924059312602 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_15_3 : 0.99673064492790312 ≤ exp (-(kk 15 * 3)) ∧ exp (-(kk 15 * 3)) ≤ 0.99673064493025761 := by
  rw [kkb_15, show log 2 / 635 * 3 = log 2 * (3 / 635) by ring]
  exact ⟨exp_neg_lower (3 / 635) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99673064492790312 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / 635) (by norm_num) 1 (by norm_num) 10 0.99673064493025761 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_15_6 : 0.99347197853839369 ≤ exp (-(kk 15 * 6)) ∧ exp (-(kk 15 * 6)) ≤ 0.99347197854308727 := by
  rw [kkb_15, show log 2 / 635 * 6 = log 2 * (6 / 635) by ring]
  exact ⟨exp_neg_lower (6 / 635) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99347197853839369 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (6 / 635) (by norm_num) 1 (by norm_num) 10 0.99347197854308727 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_15_7 : 0.99238812562816615 ≤ exp (-(kk 15 * 7)) ∧ exp (-(kk 15 * 7)) ≤ 0.99238812563363601 := by
  rw [kkb_15, show log 2 / 635 * 7 = log 2 * (7 / 635) by ring]
  exact ⟨exp_neg_lower (7 / 635) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99238812562816615 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (7 / 635) (by norm_num) 1 (by norm_num) 10 0.99238812563363601 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_15_15 : 0.98375976258526992 ≤ exp (-(kk 15 * 15)) ∧ exp (-(kk 15 * 15)) ≤ 0.98375976259688914 := by
  rw [kkb_15, show log 2 / 635 * 15 = log 2 * (15 / 635) by ring]
  exact ⟨exp_neg_lower (15 / 635) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98375976258526992 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (15 / 635) (by norm_num) 1 (by norm_num) 10 0.98375976259688914 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_15_16 : 0.98268650545806691 ≤ exp (-(kk 15 * 16)) ∧ exp (-(kk 15 * 16)) ≤ 0.98268650547044723 := by
  rw [kkb_15, show log 2 / 635 * 16 = log 2 * (16 / 635) by ring]
  exact ⟨exp_neg_lower (16 / 635) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98268650545806691 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (16 / 635) (by norm_num) 1 (by norm_num) 10 0.98268650547044723 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_15_29 : 0.96884025079738341 ≤ exp (-(kk 15 * 29)) ∧ exp (-(kk 15 * 29)) ≤ 0.96884025081950655 := by
  rw [kkb_15, show log 2 / 635 * 29 = log 2 * (29 / 635) by ring]
  exact ⟨exp_neg_lower (29 / 635) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.96884025079738341 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (29 / 635) (by norm_num) 1 (by norm_num) 10 0.96884025081950655 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_15_30 : 0.96778327048182664 ≤ exp (-(kk 15 * 30)) ∧ exp (-(kk 15 * 30)) ≤ 0.96778327050468767 := by
  rw [kkb_15, show log 2 / 635 * 30 = log 2 * (30 / 635) by ring]
  exact ⟨exp_neg_lower (30 / 635) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.96778327048182664 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (30 / 635) (by norm_num) 1 (by norm_num) 10 0.96778327050468767 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_15_31 : 0.96672744330517646 ≤ exp (-(kk 15 * 31)) ∧ exp (-(kk 15 * 31)) ≤ 0.96672744332877376 := by
  rw [kkb_15, show log 2 / 635 * 31 = log 2 * (31 / 635) by ring]
  exact ⟨exp_neg_lower (31 / 635) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.96672744330517646 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (31 / 635) (by norm_num) 1 (by norm_num) 10 0.96672744332877376 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_15_32 : 0.96567276800938738 ≤ exp (-(kk 15 * 32)) ∧ exp (-(kk 15 * 32)) ≤ 0.96567276803371930 := by
  rw [kkb_15, show log 2 / 635 * 32 = log 2 * (32 / 635) by ring]
  exact ⟨exp_neg_lower (32 / 635) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.96567276800938738 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (32 / 635) (by norm_num) 1 (by norm_num) 10 0.96567276803371930 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_15_71 : 0.92542564013839107 ≤ exp (-(kk 15 * 71)) ∧ exp (-(kk 15 * 71)) ≤ 0.92542564019012748 := by
  rw [kkb_15, show log 2 / 635 * 71 = log 2 * (71 / 635) by ring]
  exact ⟨exp_neg_lower (71 / 635) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.92542564013839107 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (71 / 635) (by norm_num) 1 (by norm_num) 10 0.92542564019012748 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_15_72 : 0.92441602406976391 ≤ exp (-(kk 15 * 72)) ∧ exp (-(kk 15 * 72)) ≤ 0.92441602412217176 := by
  rw [kkb_15, show log 2 / 635 * 72 = log 2 * (72 / 635) by ring]
  exact ⟨exp_neg_lower (72 / 635) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.92441602406976391 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (72 / 635) (by norm_num) 1 (by norm_num) 10 0.92441602412217176 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Xb_B71_15 : 0.86418586292457851 ≤ B71 15 ∧ B71 15 ≤ 0.86418586301040922 := by
  have hE := Eb_15_71
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B71
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A9_6_15 : 0.86801964678864696 ≤ A9 15 6 ∧ A9 15 6 ≤ 0.86801964687667383 := by
  have hE := Eb_15_6
  have hP := Xb_B71_15
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A9_7_15 : 0.86865617315773200 ≤ A9 15 7 ∧ A9 15 7 ≤ 0.86865617324612174 := by
  have hE := Eb_15_7
  have hP := Xb_B71_15
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A6_15_15 : 0.87427222308221649 ≤ A6 15 15 ∧ A6 15 15 ≤ 0.87427222317318882 := by
  have hE := Eb_15_15
  have hP := Xb_A9_7_15
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A6_16_15 : 0.87464336701652572 ≤ A6 15 16 ∧ A6 15 16 ≤ 0.87464336710766639 := by
  have hE := Eb_15_16
  have hP := Xb_A9_7_15
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A3_29_15 : 0.87784732563011789 ≤ A3 15 29 ∧ A3 15 29 ≤ 0.87784732572069343 := by
  have hE := Eb_15_29
  have hP := Xb_A6_16_15
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A3_30_15 : 0.87795600818607958 ≤ A3 15 30 ∧ A3 15 30 ≤ 0.87795600827663466 := by
  have hE := Eb_15_30
  have hP := Xb_A6_16_15
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_B72_15 : 0.86586081598131705 ≤ B72 15 ∧ B72 15 ≤ 0.86586081606826168 := by
  have hE := Eb_15_72
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B72
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C9_2_15 : 0.86713788217583936 ≤ C9 15 2 ∧ C9 15 2 ≤ 0.86713788226351461 := by
  have hE := Eb_15_2
  have hP := Xb_B72_15
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C9_3_15 : 0.86777537052791102 ≤ C9 15 3 ∧ C9 15 3 ≤ 0.86777537061595021 := by
  have hE := Eb_15_3
  have hP := Xb_B72_15
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C6_15_15 : 0.87340572489620909 ≤ C6 15 15 ∧ C6 15 15 ≤ 0.87340572498684679 := by
  have hE := Eb_15_15
  have hP := Xb_C9_3_15
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C6_16_15 : 0.87377781415821776 ≤ C6 15 16 ∧ C6 15 16 ≤ 0.87377781424902485 := by
  have hE := Eb_15_16
  have hP := Xb_C9_3_15
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C3_31_15 : 0.87722781847033176 ≤ C3 15 31 ∧ C3 15 31 ≤ 0.87722781856056426 := by
  have hE := Eb_15_31
  have hP := Xb_C6_16_15
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C3_32_15 : 0.87733717689300340 ≤ C3 15 32 ∧ C3 15 32 ≤ 0.87733717698321630 := by
  have hE := Eb_15_32
  have hP := Xb_C6_16_15
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
end Marsh.P16
