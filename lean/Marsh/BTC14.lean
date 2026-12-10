import Marsh.BTCore

open Real

namespace Marsh.P16

lemma kkb_14 : kk 14 = log 2 / 498 := by simp [kk, ht]
lemma Eb_14_2 : 0.99722014734818632 ≤ exp (-(kk 14 * 2)) ∧ exp (-(kk 14 * 2)) ≤ 0.99722014735018878 := by
  rw [kkb_14, show log 2 / 498 * 2 = log 2 * (2 / 498) by ring]
  exact ⟨exp_neg_lower (2 / 498) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99722014734818632 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (2 / 498) (by norm_num) 1 (by norm_num) 10 0.99722014735018878 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_14_3 : 0.99583312020906419 ≤ exp (-(kk 14 * 3)) ∧ exp (-(kk 14 * 3)) ≤ 0.99583312021206369 := by
  rw [kkb_14, show log 2 / 498 * 3 = log 2 * (3 / 498) by ring]
  exact ⟨exp_neg_lower (3 / 498) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99583312020906419 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / 498) (by norm_num) 1 (by norm_num) 10 0.99583312021206369 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_14_6 : 0.99168360330532049 ≤ exp (-(kk 14 * 6)) ∧ exp (-(kk 14 * 6)) ≤ 0.99168360331129449 := by
  rw [kkb_14, show log 2 / 498 * 6 = log 2 * (6 / 498) by ring]
  exact ⟨exp_neg_lower (6 / 498) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99168360330532049 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (6 / 498) (by norm_num) 1 (by norm_num) 10 0.99168360331129449 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_14_7 : 0.99030427690997576 ≤ exp (-(kk 14 * 7)) ∧ exp (-(kk 14 * 7)) ≤ 0.99030427691693574 := by
  rw [kkb_14, show log 2 / 498 * 7 = log 2 * (7 / 498) by ring]
  exact ⟨exp_neg_lower (7 / 498) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99030427690997576 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (7 / 498) (by norm_num) 1 (by norm_num) 10 0.99030427691693574 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_14_15 : 0.97933850793269758 ≤ exp (-(kk 14 * 15)) ∧ exp (-(kk 14 * 15)) ≤ 0.97933850794744667 := by
  rw [kkb_14, show log 2 / 498 * 15 = log 2 * (15 / 498) by ring]
  exact ⟨exp_neg_lower (15 / 498) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.97933850793269758 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (15 / 498) (by norm_num) 1 (by norm_num) 10 0.97933850794744667 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_14_16 : 0.97797635225172562 ≤ exp (-(kk 14 * 16)) ∧ exp (-(kk 14 * 16)) ≤ 0.97797635226743609 := by
  rw [kkb_14, show log 2 / 498 * 16 = log 2 * (16 / 498) by ring]
  exact ⟨exp_neg_lower (16 / 498) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.97797635225172562 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (16 / 498) (by norm_num) 1 (by norm_num) 10 0.97797635226743609 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_14_29 : 0.96043978268447000 ≤ exp (-(kk 14 * 29)) ∧ exp (-(kk 14 * 29)) ≤ 0.96043978271243463 := by
  rw [kkb_14, show log 2 / 498 * 29 = log 2 * (29 / 498) by ring]
  exact ⟨exp_neg_lower (29 / 498) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.96043978268447000 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (29 / 498) (by norm_num) 1 (by norm_num) 10 0.96043978271243463 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_14_30 : 0.95910391311984237 ≤ exp (-(kk 14 * 30)) ∧ exp (-(kk 14 * 30)) ≤ 0.95910391314873105 := by
  rw [kkb_14, show log 2 / 498 * 30 = log 2 * (30 / 498) by ring]
  exact ⟨exp_neg_lower (30 / 498) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.95910391311984237 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (30 / 498) (by norm_num) 1 (by norm_num) 10 0.95910391314873105 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_14_31 : 0.95776990160766724 ≤ exp (-(kk 14 * 31)) ∧ exp (-(kk 14 * 31)) ≤ 0.95776990163747735 := by
  rw [kkb_14, show log 2 / 498 * 31 = log 2 * (31 / 498) by ring]
  exact ⟨exp_neg_lower (31 / 498) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.95776990160766724 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (31 / 498) (by norm_num) 1 (by norm_num) 10 0.95776990163747735 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_14_32 : 0.95643774556359131 ≤ exp (-(kk 14 * 32)) ∧ exp (-(kk 14 * 32)) ≤ 0.95643774559432024 := by
  rw [kkb_14, show log 2 / 498 * 32 = log 2 * (32 / 498) by ring]
  exact ⟨exp_neg_lower (32 / 498) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.95643774556359131 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (32 / 498) (by norm_num) 1 (by norm_num) 10 0.95643774559432024 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_14_71 : 0.90590377387817744 ≤ exp (-(kk 14 * 71)) ∧ exp (-(kk 14 * 71)) ≤ 0.90590377394275495 := by
  rw [kkb_14, show log 2 / 498 * 71 = log 2 * (71 / 498) by ring]
  exact ⟨exp_neg_lower (71 / 498) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.90590377387817744 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (71 / 498) (by norm_num) 1 (by norm_num) 10 0.90590377394275495 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_14_72 : 0.90464375810017343 ≤ exp (-(kk 14 * 72)) ∧ exp (-(kk 14 * 72)) ≤ 0.90464375816556940 := by
  rw [kkb_14, show log 2 / 498 * 72 = log 2 * (72 / 498) by ring]
  exact ⟨exp_neg_lower (72 / 498) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.90464375810017343 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (72 / 498) (by norm_num) 1 (by norm_num) 10 0.90464375816556940 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Xb_B71_14 : 0.89657263902896953 ≤ B71 14 ∧ B71 14 ≤ 0.89657263913610363 := by
  have hE := Eb_14_71
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B71
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A9_6_14 : 0.90118736065513036 ≤ A9 14 6 ∧ A9 14 6 ≤ 0.90118736076468844 := by
  have hE := Eb_14_6
  have hP := Xb_B71_14
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A9_7_14 : 0.90195274109329854 ≤ A9 14 7 ∧ A9 14 7 ≤ 0.90195274120325596 := by
  have hE := Eb_14_7
  have hP := Xb_B71_14
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A6_15_14 : 0.90840975197000894 ≤ A6 14 15 ∧ A6 14 15 ≤ 0.90840975208230379 := by
  have hE := Eb_14_15
  have hP := Xb_A9_7_14
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A6_16_14 : 0.90883544504286300 ≤ A6 14 16 ∧ A6 14 16 ≤ 0.90883544515530851 := by
  have hE := Eb_14_16
  have hP := Xb_A9_7_14
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A3_29_14 : 0.91155052426975082 ≤ A3 14 29 ∧ A3 14 29 ≤ 0.91155052437966723 := by
  have hE := Eb_14_29
  have hP := Xb_A6_16_14
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A3_30_14 : 0.91164220707512771 ≤ A3 14 30 ∧ A3 14 30 ≤ 0.91164220718495732 := by
  have hE := Eb_14_30
  have hP := Xb_A6_16_14
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_B72_14 : 0.89866300520332036 ≤ B72 14 ∧ B72 14 ≤ 0.89866300531181228 := by
  have hE := Eb_14_72
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B72
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C9_2_14 : 0.90019971885308213 ≤ C9 14 2 ∧ C9 14 2 ≤ 0.90019971896237944 := by
  have hE := Eb_14_2
  have hP := Xb_B72_14
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C9_3_14 : 0.90096647299592909 ≤ C9 14 3 ∧ C9 14 3 ≤ 0.90096647310562708 := by
  have hE := Eb_14_3
  have hP := Xb_B72_14
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C6_15_14 : 0.90744386164309498 ≤ C6 14 15 ∧ C6 14 15 ≤ 0.90744386175515030 := by
  have hE := Eb_14_15
  have hP := Xb_C9_3_14
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C6_16_14 : 0.90787089816663988 ≤ C6 14 16 ∧ C6 14 16 ≤ 0.90787089827884717 := by
  have hE := Eb_14_16
  have hP := Xb_C9_3_14
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C3_31_14 : 0.91080994839271082 ≤ C3 14 31 ∧ C3 14 31 ≤ 0.91080994850225426 := by
  have hE := Eb_14_31
  have hP := Xb_C6_16_14
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C3_32_14 : 0.91090266126034830 ≤ C3 14 32 ∧ C3 14 32 ≤ 0.91090266136980622 := by
  have hE := Eb_14_32
  have hP := Xb_C6_16_14
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
end Marsh.P16
