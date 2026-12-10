import Marsh.BTCore

open Real

namespace Marsh.P16

lemma kkb_2 : kk 2 = log 2 / (25/2) := by simp [kk, ht]
lemma Eb_2_2 : 0.89502507089359562 ≤ exp (-(kk 2 * 2)) ∧ exp (-(kk 2 * 2)) ≤ 0.89502507096519771 := by
  rw [kkb_2, show log 2 / (25/2) * 2 = log 2 * (2 / (25/2)) by ring]
  exact ⟨exp_neg_lower (2 / (25/2)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.89502507089359562 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (2 / (25/2)) (by norm_num) 1 (by norm_num) 10 0.89502507096519771 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_2_3 : 0.84674531231374324 ≤ exp (-(kk 2 * 3)) ∧ exp (-(kk 2 * 3)) ≤ 0.84674531241535621 := by
  rw [kkb_2, show log 2 / (25/2) * 3 = log 2 * (3 / (25/2)) by ring]
  exact ⟨exp_neg_lower (3 / (25/2)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.84674531231374324 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / (25/2)) (by norm_num) 1 (by norm_num) 10 0.84674531241535621 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_2_6 : 0.71697762392513683 ≤ exp (-(kk 2 * 6)) ∧ exp (-(kk 2 * 6)) ≤ 0.71697762409980152 := by
  rw [kkb_2, show log 2 / (25/2) * 6 = log 2 * (6 / (25/2)) by ring]
  exact ⟨exp_neg_lower (6 / (25/2)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.71697762392513683 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (6 / (25/2)) (by norm_num) 1 (by norm_num) 10 0.71697762409980152 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_2_7 : 0.67830216363202584 ≤ exp (-(kk 2 * 7)) ∧ exp (-(kk 2 * 7)) ≤ 0.67830216383278001 := by
  rw [kkb_2, show log 2 / (25/2) * 7 = log 2 * (7 / (25/2)) by ring]
  exact ⟨exp_neg_lower (7 / (25/2)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.67830216363202584 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (7 / (25/2)) (by norm_num) 1 (by norm_num) 10 0.67830216383278001 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_2_15 : 0.43527528152118363 ≤ exp (-(kk 2 * 15)) ∧ exp (-(kk 2 * 15)) ≤ 0.43527528180929967 := by
  rw [kkb_2, show log 2 / (25/2) * 15 = log 2 * (15 / (25/2)) by ring]
  exact ⟨exp_neg_lower (15 / (25/2)) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.43527528152118363 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (15 / (25/2)) (by norm_num) 2 (by norm_num) 10 0.43527528180929967 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_2_16 : 0.41179550850475536 ≤ exp (-(kk 2 * 16)) ∧ exp (-(kk 2 * 16)) ≤ 0.41179550881559092 := by
  rw [kkb_2, show log 2 / (25/2) * 16 = log 2 * (16 / (25/2)) by ring]
  exact ⟨exp_neg_lower (16 / (25/2)) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.41179550850475536 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (16 / (25/2)) (by norm_num) 2 (by norm_num) 10 0.41179550881559092 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_2_29 : 0.20026746928485830 ≤ exp (-(kk 2 * 29)) ∧ exp (-(kk 2 * 29)) ≤ 0.20026746953508442 := by
  rw [kkb_2, show log 2 / (25/2) * 29 = log 2 * (29 / (25/2)) by ring]
  exact ⟨exp_neg_lower (29 / (25/2)) (by norm_num) 4 (by norm_num) 10 (by norm_num) 0.20026746928485830 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (29 / (25/2)) (by norm_num) 4 (by norm_num) 10 0.20026746953508442 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_2_30 : 0.18946457070334566 ≤ exp (-(kk 2 * 30)) ∧ exp (-(kk 2 * 30)) ≤ 0.18946457095416525 := by
  rw [kkb_2, show log 2 / (25/2) * 30 = log 2 * (30 / (25/2)) by ring]
  exact ⟨exp_neg_lower (30 / (25/2)) (by norm_num) 4 (by norm_num) 10 (by norm_num) 0.18946457070334566 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (30 / (25/2)) (by norm_num) 4 (by norm_num) 10 0.18946457095416525 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_2_31 : 0.17924440589362467 ≤ exp (-(kk 2 * 31)) ∧ exp (-(kk 2 * 31)) ≤ 0.17924440614627337 := by
  rw [kkb_2, show log 2 / (25/2) * 31 = log 2 * (31 / (25/2)) by ring]
  exact ⟨exp_neg_lower (31 / (25/2)) (by norm_num) 4 (by norm_num) 10 (by norm_num) 0.17924440589362467 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (31 / (25/2)) (by norm_num) 4 (by norm_num) 10 0.17924440614627337 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_2_32 : 0.16957554082469005 ≤ exp (-(kk 2 * 32)) ∧ exp (-(kk 2 * 32)) ≤ 0.16957554108069142 := by
  rw [kkb_2, show log 2 / (25/2) * 32 = log 2 * (32 / (25/2)) by ring]
  exact ⟨exp_neg_lower (32 / (25/2)) (by norm_num) 4 (by norm_num) 10 (by norm_num) 0.16957554082469005 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (32 / (25/2)) (by norm_num) 4 (by norm_num) 10 0.16957554108069142 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_2_71 : 0.019505164798823365 ≤ exp (-(kk 2 * 71)) ∧ exp (-(kk 2 * 71)) ≤ 0.019505164878315761 := by
  rw [kkb_2, show log 2 / (25/2) * 71 = log 2 * (71 / (25/2)) by ring]
  exact ⟨exp_neg_lower (71 / (25/2)) (by norm_num) 8 (by norm_num) 10 (by norm_num) 0.019505164798823365 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (71 / (25/2)) (by norm_num) 8 (by norm_num) 10 0.019505164878315761 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_2_72 : 0.018453010308074399 ≤ exp (-(kk 2 * 72)) ∧ exp (-(kk 2 * 72)) ≤ 0.018453010387258103 := by
  rw [kkb_2, show log 2 / (25/2) * 72 = log 2 * (72 / (25/2)) by ring]
  exact ⟨exp_neg_lower (72 / (25/2)) (by norm_num) 8 (by norm_num) 10 (by norm_num) 0.018453010308074399 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (72 / (25/2)) (by norm_num) 8 (by norm_num) 10 0.018453010387258103 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Xb_B71_2 : 2.3671079314668741 ≤ B71 2 ∧ B71 2 ≤ 2.3671079315987521 := by
  have hE := Eb_2_71
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B71
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A9_6_2 : 2.1079610594117184 ≤ A9 2 6 ∧ A9 2 6 ≤ 2.1079610596662022 := by
  have hE := Eb_2_6
  have hP := Xb_B71_2
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A9_7_2 : 2.0725482249240241 ≤ A9 2 7 ∧ A9 2 7 ≤ 2.0725482251972961 := by
  have hE := Eb_2_7
  have hP := Xb_B71_2
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A6_15_2 : 1.5879685467468466 ≤ A6 2 15 ∧ A6 2 15 ≤ 1.5879685471130222 := by
  have hE := Eb_2_15
  have hP := Xb_A9_7_2
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A6_16_2 : 1.5678209943559718 ≤ A6 2 16 ∧ A6 2 16 ≤ 1.5678209947352263 := by
  have hE := Eb_2_16
  have hP := Xb_A9_7_2
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A3_29_2 : 1.0956957004318779 ≤ A3 2 29 ∧ A3 2 29 ≤ 1.0956957006555524 := by
  have hE := Eb_2_29
  have hP := Xb_A6_16_2
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A3_30_2 : 1.0893181661036595 ≤ A3 2 30 ∧ A3 2 30 ≤ 1.0893181663235872 := by
  have hE := Eb_2_30
  have hP := Xb_A6_16_2
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_B72_2 : 2.3688534557675388 ≤ B72 2 ∧ B72 2 ≤ 2.3688534558989046 := by
  have hE := Eb_2_72
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B72
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C9_2_2 : 2.2725508776101658 ≤ C9 2 2 ∧ C9 2 2 ≤ 2.2725508777934284 := by
  have hE := Eb_2_2
  have hP := Xb_B72_2
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C9_3_2 : 2.2282596810012826 ≤ C9 2 3 ∧ C9 2 3 ≤ 2.2282596812057344 := by
  have hE := Eb_2_3
  have hP := Xb_B72_2
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C6_15_2 : 1.6557458946269487 ≤ C6 2 15 ∧ C6 2 15 ≤ 1.6557458950080316 := by
  have hE := Eb_2_15
  have hP := Xb_C9_3_2
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C6_16_2 : 1.6319422725913224 ≤ C6 2 16 ∧ C6 2 16 ≤ 1.6319422729906376 := by
  have hE := Eb_2_16
  have hP := Xb_C9_3_2
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C3_31_2 : 1.0947780314076996 ≤ C3 2 31 ∧ C3 2 31 ≤ 1.0947780316446270 := by
  have hE := Eb_2_31
  have hP := Xb_C6_16_2
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C3_32_2 : 1.0884499983060599 ≤ C3 2 32 ∧ C3 2 32 ≤ 1.0884499985413206 := by
  have hE := Eb_2_32
  have hP := Xb_C6_16_2
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
