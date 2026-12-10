import Marsh.BTCore

open Real

namespace Marsh.P16

lemma kkb_13 : kk 13 = log 2 / 390 := by simp [kk, ht]
lemma Eb_13_2 : 0.99645170918783518 ≤ exp (-(kk 13 * 2)) ∧ exp (-(kk 13 * 2)) ≤ 0.99645170919039020 := by
  rw [kkb_13, show log 2 / 390 * 2 = log 2 * (2 / 390) by ring]
  exact ⟨exp_neg_lower (2 / 390) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99645170918783518 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (2 / 390) (by norm_num) 1 (by norm_num) 10 0.99645170919039020 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_13_3 : 0.99468228796550039 ≤ exp (-(kk 13 * 3)) ∧ exp (-(kk 13 * 3)) ≤ 0.99468228796932610 := by
  rw [kkb_13, show log 2 / 390 * 3 = log 2 * (3 / 390) by ring]
  exact ⟨exp_neg_lower (3 / 390) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99468228796550039 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / 390) (by norm_num) 1 (by norm_num) 10 0.99468228796932610 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_13_6 : 0.98939285399228265 ≤ exp (-(kk 13 * 6)) ∧ exp (-(kk 13 * 6)) ≤ 0.98939285399989338 := by
  rw [kkb_13, show log 2 / 390 * 6 = log 2 * (6 / 390) by ring]
  exact ⟨exp_neg_lower (6 / 390) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98939285399228265 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (6 / 390) (by norm_num) 1 (by norm_num) 10 0.98939285399989338 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_13_7 : 0.98763596733441620 ≤ exp (-(kk 13 * 7)) ∧ exp (-(kk 13 * 7)) ≤ 0.98763596734327961 := by
  rw [kkb_13, show log 2 / 390 * 7 = log 2 * (7 / 390) by ring]
  exact ⟨exp_neg_lower (7 / 390) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98763596733441620 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (7 / 390) (by norm_num) 1 (by norm_num) 10 0.98763596734327961 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_13_15 : 0.97369272068844414 ≤ exp (-(kk 13 * 15)) ∧ exp (-(kk 13 * 15)) ≤ 0.97369272070716901 := by
  rw [kkb_13, show log 2 / 390 * 15 = log 2 * (15 / 390) by ring]
  exact ⟨exp_neg_lower (15 / 390) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.97369272068844414 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (15 / 390) (by norm_num) 1 (by norm_num) 10 0.97369272070716901 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_13_16 : 0.97196371310269443 ≤ exp (-(kk 13 * 16)) ∧ exp (-(kk 13 * 16)) ≤ 0.97196371312263215 := by
  rw [kkb_13, show log 2 / 390 * 16 = log 2 * (16 / 390) by ring]
  exact ⟨exp_neg_lower (16 / 390) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.97196371310269443 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (16 / 390) (by norm_num) 1 (by norm_num) 10 0.97196371312263215 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_13_29 : 0.94976403120706153 ≤ exp (-(kk 13 * 29)) ∧ exp (-(kk 13 * 29)) ≤ 0.94976403124237328 := by
  rw [kkb_13, show log 2 / 390 * 29 = log 2 * (29 / 390) by ring]
  exact ⟨exp_neg_lower (29 / 390) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.94976403120706153 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (29 / 390) (by norm_num) 1 (by norm_num) 10 0.94976403124237328 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_13_30 : 0.94807751432166450 ≤ exp (-(kk 13 * 30)) ∧ exp (-(kk 13 * 30)) ≤ 0.94807751435812903 := by
  rw [kkb_13, show log 2 / 390 * 30 = log 2 * (30 / 390) by ring]
  exact ⟨exp_neg_lower (30 / 390) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.94807751432166450 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (30 / 390) (by norm_num) 1 (by norm_num) 10 0.94807751435812903 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_13_31 : 0.94639399222140490 ≤ exp (-(kk 13 * 31)) ∧ exp (-(kk 13 * 31)) ≤ 0.94639399225901801 := by
  rw [kkb_13, show log 2 / 390 * 31 = log 2 * (31 / 390) by ring]
  exact ⟨exp_neg_lower (31 / 390) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.94639399222140490 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (31 / 390) (by norm_num) 1 (by norm_num) 10 0.94639399225901801 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_13_32 : 0.94471345958837689 ≤ exp (-(kk 13 * 32)) ∧ exp (-(kk 13 * 32)) ≤ 0.94471345962713437 := by
  rw [kkb_13, show log 2 / 390 * 32 = log 2 * (32 / 390) by ring]
  exact ⟨exp_neg_lower (32 / 390) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.94471345958837689 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (32 / 390) (by norm_num) 1 (by norm_num) 10 0.94471345962713437 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_13_71 : 0.88144882532367049 ≤ exp (-(kk 13 * 71)) ∧ exp (-(kk 13 * 71)) ≤ 0.88144882540390519 := by
  rw [kkb_13, show log 2 / 390 * 71 = log 2 * (71 / 390) by ring]
  exact ⟨exp_neg_lower (71 / 390) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.88144882532367049 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (71 / 390) (by norm_num) 1 (by norm_num) 10 0.88144882540390519 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_13_72 : 0.87988361725232203 ≤ exp (-(kk 13 * 72)) ∧ exp (-(kk 13 * 72)) ≤ 0.87988361733354234 := by
  rw [kkb_13, show log 2 / 390 * 72 = log 2 * (72 / 390) by ring]
  exact ⟨exp_neg_lower (72 / 390) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.87988361725232203 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (72 / 390) (by norm_num) 1 (by norm_num) 10 0.87988361733354234 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Xb_B71_13 : 0.93714339865492128 ≤ B71 13 ∧ B71 13 ≤ 0.93714339878803066 := by
  have hE := Eb_13_71
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B71
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A9_6_13 : 0.94259890418568916 ≤ A9 13 6 ∧ A9 13 6 ≤ 0.94259890432130102 := by
  have hE := Eb_13_6
  have hP := Xb_B71_13
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A9_7_13 : 0.94350251245807387 ≤ A9 13 7 ∧ A9 13 7 ≤ 0.94350251259409615 := by
  have hE := Eb_13_7
  have hP := Xb_B71_13
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A6_15_13 : 0.95063085091027814 ≤ A6 13 15 ∧ A6 13 15 ≤ 0.95063085104779583 := by
  have hE := Eb_13_15
  have hP := Xb_A9_7_13
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A6_16_13 : 0.95109935056437827 ≤ A6 13 16 ∧ A6 13 16 ≤ 0.95109935070198942 := by
  have hE := Eb_13_16
  have hP := Xb_A9_7_13
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A3_29_13 : 0.95242395497763821 ≤ A3 13 29 ∧ A3 13 29 ≤ 0.95242395510926743 := by
  have hE := Eb_13_29
  have hP := Xb_A6_16_13
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A3_30_13 : 0.95246842446360922 ≤ A3 13 30 ∧ A3 13 30 ≤ 0.95246842459503675 := by
  have hE := Eb_13_30
  have hP := Xb_A6_16_13
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_B72_13 : 0.93974007884365325 ≤ B72 13 ∧ B72 13 ≤ 0.93974007897839776 := by
  have hE := Eb_13_72
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B72
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C9_2_13 : 0.94155583477502223 ≤ C9 13 2 ∧ C9 13 2 ≤ 0.94155583491059611 := by
  have hE := Eb_13_2
  have hP := Xb_B72_13
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C9_3_13 : 0.94246129524870606 ≤ C9 13 3 ∧ C9 13 3 ≤ 0.94246129538469177 := by
  have hE := Eb_13_3
  have hP := Xb_B72_13
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C6_15_13 : 0.94961702529284167 ≤ C6 13 15 ∧ C6 13 15 ≤ 0.94961702543034325 := by
  have hE := Eb_13_15
  have hP := Xb_C9_3_13
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C6_16_13 : 0.95008732521939395 ≤ C6 13 16 ∧ C6 13 16 ≤ 0.95008732535699031 := by
  have hE := Eb_13_16
  have hP := Xb_C9_3_13
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C3_31_13 : 0.95155504027762868 ≤ C3 13 31 ∧ C3 13 31 ≤ 0.95155504040887890 := by
  have hE := Eb_13_31
  have hP := Xb_C6_16_13
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C3_32_13 : 0.95160105271454785 ≤ C3 13 32 ∧ C3 13 32 ≤ 0.95160105284559816 := by
  have hE := Eb_13_32
  have hP := Xb_C6_16_13
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
end Marsh.P16
