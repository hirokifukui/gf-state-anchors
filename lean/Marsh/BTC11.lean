import Marsh.BTCore

open Real

namespace Marsh.P16

lemma kkb_11 : kk 11 = log 2 / 239 := by simp [kk, ht]
lemma Eb_11_2 : 0.99421639499341695 ≤ exp (-(kk 11 * 2)) ∧ exp (-(kk 11 * 2)) ≤ 0.99421639499757686 := by
  rw [kkb_11, show log 2 / 239 * 2 = log 2 * (2 / 239) by ring]
  exact ⟨exp_neg_lower (2 / 239) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99421639499341695 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (2 / 239) (by norm_num) 1 (by norm_num) 10 0.99421639499757686 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_11_3 : 0.99133714839038362 ≤ exp (-(kk 11 * 3)) ∧ exp (-(kk 11 * 3)) ≤ 0.99133714839660541 := by
  rw [kkb_11, show log 2 / 239 * 3 = log 2 * (3 / 239) by ring]
  exact ⟨exp_neg_lower (3 / 239) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99133714839038362 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / 239) (by norm_num) 1 (by norm_num) 10 0.99133714839660541 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_11_6 : 0.98274934177877748 ≤ exp (-(kk 11 * 6)) ∧ exp (-(kk 11 * 6)) ≤ 0.98274934179111326 := by
  rw [kkb_11, show log 2 / 239 * 6 = log 2 * (6 / 239) by ring]
  exact ⟨exp_neg_lower (6 / 239) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98274934177877748 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (6 / 239) (by norm_num) 1 (by norm_num) 10 0.98274934179111326 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_11_7 : 0.97990330371483213 ≤ exp (-(kk 11 * 7)) ∧ exp (-(kk 11 * 7)) ≤ 0.97990330372918219 := by
  rw [kkb_11, show log 2 / 239 * 7 = log 2 * (7 / 239) by ring]
  exact ⟨exp_neg_lower (7 / 239) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.97990330371483213 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (7 / 239) (by norm_num) 1 (by norm_num) 10 0.97990330372918219 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_11_15 : 0.95742971900517399 ≤ exp (-(kk 11 * 15)) ∧ exp (-(kk 11 * 15)) ≤ 0.95742971903521887 := by
  rw [kkb_11, show log 2 / 239 * 15 = log 2 * (15 / 239) by ring]
  exact ⟨exp_neg_lower (15 / 239) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.95742971900517399 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (15 / 239) (by norm_num) 1 (by norm_num) 10 0.95742971903521887 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_11_16 : 0.95465700646495577 ≤ exp (-(kk 11 * 16)) ∧ exp (-(kk 11 * 16)) ≤ 0.95465700649691082 := by
  rw [kkb_11, show log 2 / 239 * 16 = log 2 * (16 / 239) by ring]
  exact ⟨exp_neg_lower (16 / 239) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.95465700646495577 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (16 / 239) (by norm_num) 1 (by norm_num) 10 0.95465700649691082 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_11_29 : 0.91933405448631250 ≤ exp (-(kk 11 * 29)) ∧ exp (-(kk 11 * 29)) ≤ 0.91933405454208801 := by
  rw [kkb_11, show log 2 / 239 * 29 = log 2 * (29 / 239) by ring]
  exact ⟨exp_neg_lower (29 / 239) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.91933405448631250 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (29 / 239) (by norm_num) 1 (by norm_num) 10 0.91933405454208801 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_11_30 : 0.91667166683432643 ≤ exp (-(kk 11 * 30)) ∧ exp (-(kk 11 * 30)) ≤ 0.91667166689185814 := by
  rw [kkb_11, show log 2 / 239 * 30 = log 2 * (30 / 239) by ring]
  exact ⟨exp_neg_lower (30 / 239) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.91667166683432643 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (30 / 239) (by norm_num) 1 (by norm_num) 10 0.91667166689185814 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_11_31 : 0.91401698944606317 ≤ exp (-(kk 11 * 31)) ∧ exp (-(kk 11 * 31)) ≤ 0.91401698950534045 := by
  rw [kkb_11, show log 2 / 239 * 31 = log 2 * (31 / 239) by ring]
  exact ⟨exp_neg_lower (31 / 239) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.91401698944606317 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (31 / 239) (by norm_num) 1 (by norm_num) 10 0.91401698950534045 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_11_32 : 0.91136999999263060 ≤ exp (-(kk 11 * 32)) ∧ exp (-(kk 11 * 32)) ≤ 0.91137000005364284 := by
  rw [kkb_11, show log 2 / 239 * 32 = log 2 * (32 / 239) by ring]
  exact ⟨exp_neg_lower (32 / 239) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.91136999999263060 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (32 / 239) (by norm_num) 1 (by norm_num) 10 0.91137000005364284 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_11_71 : 0.81390305587108123 ≤ exp (-(kk 11 * 71)) ∧ exp (-(kk 11 * 71)) ≤ 0.81390305599200231 := by
  rw [kkb_11, show log 2 / 239 * 71 = log 2 * (71 / 239) by ring]
  exact ⟨exp_neg_lower (71 / 239) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.81390305587108123 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (71 / 239) (by norm_num) 1 (by norm_num) 10 0.81390305599200231 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_11_72 : 0.81154599595875594 ≤ exp (-(kk 11 * 72)) ∧ exp (-(kk 11 * 72)) ≤ 0.81154599608102866 := by
  rw [kkb_11, show log 2 / 239 * 72 = log 2 * (72 / 239) by ring]
  exact ⟨exp_neg_lower (72 / 239) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.81154599595875594 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (72 / 239) (by norm_num) 1 (by norm_num) 10 0.81154599608102866 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Xb_B71_11 : 1.0492018301092681 ≤ B71 11 ∧ B71 11 ≤ 1.0492018303098763 := by
  have hE := Eb_11_71
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B71
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A9_6_11 : 1.0561411690643928 ≤ A9 11 6 ∧ A9 11 6 ≤ 1.0561411692665028 := by
  have hE := Eb_11_6
  have hP := Xb_B71_11
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A9_7_11 : 1.0572860310488910 ≤ A9 11 7 ∧ A9 11 7 ≤ 1.0572860312512403 := by
  have hE := Eb_11_7
  have hP := Xb_B71_11
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A6_15_11 : 1.0639772690594562 ≤ A6 11 15 ∧ A6 11 15 ≤ 1.0639772692579140 := by
  have hE := Eb_11_15
  have hP := Xb_A9_7_11
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A6_16_11 : 1.0644130867028503 ≤ A6 11 16 ∧ A6 11 16 ≤ 1.0644130869010474 := by
  have hE := Eb_11_16
  have hP := Xb_A9_7_11
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A3_29_11 : 1.0573994984102498 ≤ A3 11 29 ∧ A3 11 29 ≤ 1.0573994985973087 := by
  have hE := Eb_11_29
  have hP := Xb_A6_16_11
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A3_30_11 : 1.0571680142226236 ≤ A3 11 30 ∧ A3 11 30 ≤ 1.0571680144093075 := by
  have hE := Eb_11_30
  have hP := Xb_A6_16_11
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_B72_11 : 1.0531121925015734 ≤ B72 11 ∧ B72 11 ≤ 1.0531121927044239 := by
  have hE := Eb_11_72
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B72
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C9_2_11 : 1.0554161193589606 ≤ C9 11 2 ∧ C9 11 2 ≤ 1.0554161195622951 := by
  have hE := Eb_11_2
  have hP := Xb_B72_11
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C9_3_11 : 1.0565630810844310 ≤ C9 11 3 ∧ C9 11 3 ≤ 1.0565630812880029 := by
  have hE := Eb_11_3
  have hP := Xb_B72_11
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C6_15_11 : 1.0632850952781067 ≤ C6 11 15 ∧ C6 11 15 ≤ 1.0632850954777568 := by
  have hE := Eb_11_15
  have hP := Xb_C9_3_11
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C6_16_11 : 1.0637229174539319 ≤ C6 11 16 ∧ C6 11 16 ≤ 1.0637229176533192 := by
  have hE := Eb_11_16
  have hP := Xb_C9_3_11
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C3_31_11 : 1.0563063739931509 ≤ C3 11 31 ∧ C3 11 31 ≤ 1.0563063741805074 := by
  have hE := Eb_11_31
  have hP := Xb_C6_16_11
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C3_32_11 : 1.0560780554893542 ≤ C3 11 32 ∧ C3 11 32 ≤ 1.0560780556763326 := by
  have hE := Eb_11_32
  have hP := Xb_C6_16_11
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
