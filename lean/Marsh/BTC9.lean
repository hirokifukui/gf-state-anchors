import Marsh.BTCore

open Real

namespace Marsh.P16

lemma kkb_9 : kk 9 = log 2 / 146 := by simp [kk, ht]
lemma Eb_9_2 : 0.99054976989677474 ≤ exp (-(kk 9 * 2)) ∧ exp (-(kk 9 * 2)) ≤ 0.99054976990355933 := by
  rw [kkb_9, show log 2 / 146 * 2 = log 2 * (2 / 146) by ring]
  exact ⟨exp_neg_lower (2 / 146) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99054976989677474 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (2 / 146) (by norm_num) 1 (by norm_num) 10 0.99054976990355933 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_9_3 : 0.98585819784949958 ≤ exp (-(kk 9 * 3)) ∧ exp (-(kk 9 * 3)) ≤ 0.98585819785962827 := by
  rw [kkb_9, show log 2 / 146 * 3 = log 2 * (3 / 146) by ring]
  exact ⟨exp_neg_lower (3 / 146) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98585819784949958 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / 146) (by norm_num) 1 (by norm_num) 10 0.98585819785962827 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_9_6 : 0.97191638626706306 ≤ exp (-(kk 9 * 6)) ∧ exp (-(kk 9 * 6)) ≤ 0.97191638628703395 := by
  rw [kkb_9, show log 2 / 146 * 6 = log 2 * (6 / 146) by ring]
  exact ⟨exp_neg_lower (6 / 146) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.97191638626706306 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (6 / 146) (by norm_num) 1 (by norm_num) 10 0.97191638628703395 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_9_7 : 0.96731306810105670 ≤ exp (-(kk 9 * 7)) ∧ exp (-(kk 9 * 7)) ≤ 0.96731306812424572 := by
  rw [kkb_9, show log 2 / 146 * 7 = log 2 * (7 / 146) by ring]
  exact ⟨exp_neg_lower (7 / 146) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.96731306810105670 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (7 / 146) (by norm_num) 1 (by norm_num) 10 0.96731306812424572 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_9_15 : 0.93126281207319946 ≤ exp (-(kk 9 * 15)) ∧ exp (-(kk 9 * 15)) ≤ 0.93126281212103832 := by
  rw [kkb_9, show log 2 / 146 * 15 = log 2 * (15 / 146) by ring]
  exact ⟨exp_neg_lower (15 / 146) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.93126281207319946 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (15 / 146) (by norm_num) 1 (by norm_num) 10 0.93126281212103832 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_9_16 : 0.92685204270999545 ≤ exp (-(kk 9 * 16)) ∧ exp (-(kk 9 * 16)) ≤ 0.92685204276078187 := by
  rw [kkb_9, show log 2 / 146 * 16 = log 2 * (16 / 146) by ring]
  exact ⟨exp_neg_lower (16 / 146) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.92685204270999545 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (16 / 146) (by norm_num) 1 (by norm_num) 10 0.92685204276078187 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_9_29 : 0.87137755810073800 ≤ exp (-(kk 9 * 29)) ∧ exp (-(kk 9 * 29)) ≤ 0.87137755818727950 := by
  rw [kkb_9, show log 2 / 146 * 29 = log 2 * (29 / 146) by ring]
  exact ⟨exp_neg_lower (29 / 146) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.87137755810073800 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (29 / 146) (by norm_num) 1 (by norm_num) 10 0.87137755818727950 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_9_30 : 0.86725042515048316 ≤ exp (-(kk 9 * 30)) ∧ exp (-(kk 9 * 30)) ≤ 0.86725042523958503 := by
  rw [kkb_9, show log 2 / 146 * 30 = log 2 * (30 / 146) by ring]
  exact ⟨exp_neg_lower (30 / 146) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.86725042515048316 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (30 / 146) (by norm_num) 1 (by norm_num) 10 0.86725042523958503 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_9_31 : 0.86314283966989945 ≤ exp (-(kk 9 * 31)) ∧ exp (-(kk 9 * 31)) ≤ 0.86314283976153557 := by
  rw [kkb_9, show log 2 / 146 * 31 = log 2 * (31 / 146) by ring]
  exact ⟨exp_neg_lower (31 / 146) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.86314283966989945 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (31 / 146) (by norm_num) 1 (by norm_num) 10 0.86314283976153557 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_9_32 : 0.85905470907569111 ≤ exp (-(kk 9 * 32)) ∧ exp (-(kk 9 * 32)) ≤ 0.85905470916983557 := by
  rw [kkb_9, show log 2 / 146 * 32 = log 2 * (32 / 146) by ring]
  exact ⟨exp_neg_lower (32 / 146) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.85905470907569111 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (32 / 146) (by norm_num) 1 (by norm_num) 10 0.85905470916983557 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_9_71 : 0.71385285483957323 ≤ exp (-(kk 9 * 71)) ∧ exp (-(kk 9 * 71)) ≤ 0.71385285501607225 := by
  rw [kkb_9, show log 2 / 146 * 71 = log 2 * (71 / 146) by ring]
  exact ⟨exp_neg_lower (71 / 146) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.71385285483957323 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (71 / 146) (by norm_num) 1 (by norm_num) 10 0.71385285501607225 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_9_72 : 0.71047181109857420 ≤ exp (-(kk 9 * 72)) ∧ exp (-(kk 9 * 72)) ≤ 0.71047181127709158 := by
  rw [kkb_9, show log 2 / 146 * 72 = log 2 * (72 / 146) by ring]
  exact ⟨exp_neg_lower (72 / 146) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.71047181109857420 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (72 / 146) (by norm_num) 1 (by norm_num) 10 0.71047181127709158 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Xb_B71_9 : 1.2151851135283361 ≤ B71 9 ∧ B71 9 ≤ 1.2151851138211481 := by
  have hE := Eb_9_71
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B71
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A9_6_9 : 1.2218207627553772 ≤ A9 9 6 ∧ A9 9 6 ≤ 1.2218207630446848 := by
  have hE := Eb_9_6
  have hP := Xb_B71_9
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A9_7_9 : 1.2229084434549100 ≤ A9 9 7 ∧ A9 9 7 ≤ 1.2229084437436302 := by
  have hE := Eb_9_7
  have hP := Xb_B71_9
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A6_15_9 : 1.2223282023697763 ≤ A6 9 15 ∧ A6 9 15 ≤ 1.2223282026390547 := by
  have hE := Eb_9_15
  have hP := Xb_A9_7_9
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A6_16_9 : 1.2222909691096042 ≤ A6 9 16 ∧ A6 9 16 ≤ 1.2222909693776339 := by
  have hE := Eb_9_16
  have hP := Xb_A9_7_9
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A3_29_9 : 1.1908011123672574 ≤ A3 9 29 ∧ A3 9 29 ≤ 1.1908011126220000 := by
  have hE := Eb_9_29
  have hP := Xb_A6_16_9
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A3_30_9 : 1.1897906912973329 ≤ A3 9 30 ∧ A3 9 30 ≤ 1.1897906915515962 := by
  have hE := Eb_9_30
  have hP := Xb_A6_16_9
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_B72_9 : 1.2207942650913050 ≤ B72 9 ∧ B72 9 ≤ 1.2207942653874655 := by
  have hE := Eb_9_72
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B72
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C9_2_9 : 1.2229741755131674 ≤ C9 9 2 ∧ C9 9 2 ≤ 1.2229741758080942 := by
  have hE := Eb_9_2
  have hP := Xb_B72_9
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C9_3_9 : 1.2240563932675621 ≤ C9 9 3 ∧ C9 9 3 ≤ 1.2240563935618709 := by
  have hE := Eb_9_3
  have hP := Xb_B72_9
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C6_15_9 : 1.2233972453404256 ≤ C6 9 15 ∧ C6 9 15 ≤ 1.2233972456149633 := by
  have hE := Eb_9_15
  have hP := Xb_C9_3_9
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C6_16_9 : 1.2233549487383894 ≤ C6 9 16 ∧ C6 9 16 ≤ 1.2233549490116572 := by
  have hE := Eb_9_16
  have hP := Xb_C9_3_9
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C3_31_9 : 1.1897034223146600 ≤ C3 9 31 ∧ C3 9 31 ≤ 1.1897034225730615 := by
  have hE := Eb_9_31
  have hP := Xb_C6_16_9
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C3_32_9 : 1.1886982002686755 ≤ C3 9 32 ∧ C3 9 32 ≤ 1.1886982005265766 := by
  have hE := Eb_9_32
  have hP := Xb_C6_16_9
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
