import Marsh.P16Core

open Real

namespace Marsh.P16

lemma kk_3 : kk 3 = log 2 / (37/2) := by simp [kk, ht]
lemma E_3_1 : 0.96322580375046145 ≤ exp (-(kk 3 * 1)) ∧ exp (-(kk 3 * 1)) ≤ 0.96322580377649459 := by
  rw [kk_3, show log 2 / (37/2) * 1 = log 2 * (1 / (37/2)) by ring]
  refine ⟨exp_neg_lower (1 / (37/2)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.96322580375046145 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (1 / (37/2)) (by norm_num) 1 (by norm_num) 10 0.96322580377649459 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_3_3 : 0.89368470450870531 ≤ exp (-(kk 3 * 3)) ∧ exp (-(kk 3 * 3)) ≤ 0.89368470458116632 := by
  rw [kk_3, show log 2 / (37/2) * 3 = log 2 * (3 / (37/2)) by ring]
  refine ⟨exp_neg_lower (3 / (37/2)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.89368470450870531 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / (37/2)) (by norm_num) 1 (by norm_num) 10 0.89368470458116632 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_3_4 : 0.86082016779989122 ≤ exp (-(kk 3 * 4)) ∧ exp (-(kk 3 * 4)) ≤ 0.86082016789295415 := by
  rw [kk_3, show log 2 / (37/2) * 4 = log 2 * (4 / (37/2)) by ring]
  refine ⟨exp_neg_lower (4 / (37/2)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.86082016779989122 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (4 / (37/2)) (by norm_num) 1 (by norm_num) 10 0.86082016789295415 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_3_9 : 0.71376126406759618 ≤ exp (-(kk 3 * 9)) ∧ exp (-(kk 3 * 9)) ≤ 0.71376126424414940 := by
  rw [kk_3, show log 2 / (37/2) * 9 = log 2 * (9 / (37/2)) by ring]
  refine ⟨exp_neg_lower (9 / (37/2)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.71376126406759618 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (9 / (37/2)) (by norm_num) 1 (by norm_num) 10 0.71376126424414940 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_3_10 : 0.68751326726717120 ≤ exp (-(kk 3 * 10)) ∧ exp (-(kk 3 * 10)) ≤ 0.68751326746079702 := by
  rw [kk_3, show log 2 / (37/2) * 10 = log 2 * (10 / (37/2)) by ring]
  refine ⟨exp_neg_lower (10 / (37/2)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.68751326726717120 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (10 / (37/2)) (by norm_num) 1 (by norm_num) 10 0.68751326746079702 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_3_24 : 0.40688773609129065 ≤ exp (-(kk 3 * 24)) ∧ exp (-(kk 3 * 24)) ≤ 0.40688773640833335 := by
  rw [kk_3, show log 2 / (37/2) * 24 = log 2 * (24 / (37/2)) by ring]
  refine ⟨exp_neg_lower (24 / (37/2)) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.40688773609129065 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (24 / (37/2)) (by norm_num) 2 (by norm_num) 10 0.40688773640833335 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_3_25 : 0.39192476663159096 ≤ exp (-(kk 3 * 25)) ∧ exp (-(kk 3 * 25)) ≤ 0.39192476697193181 := by
  rw [kk_3, show log 2 / (37/2) * 25 = log 2 * (25 / (37/2)) by ring]
  refine ⟨exp_neg_lower (25 / (37/2)) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.39192476663159096 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (25 / (37/2)) (by norm_num) 2 (by norm_num) 10 0.39192476697193181 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_3_60 : 0.10560549102492247 ≤ exp (-(kk 3 * 60)) ∧ exp (-(kk 3 * 60)) ≤ 0.10560549123063923 := by
  rw [kk_3, show log 2 / (37/2) * 60 = log 2 * (60 / (37/2)) by ring]
  refine ⟨exp_neg_lower (60 / (37/2)) (by norm_num) 5 (by norm_num) 10 (by norm_num) 0.10560549102492247 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (60 / (37/2)) (by norm_num) 5 (by norm_num) 10 0.10560549123063923 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma X_Pb_3 : 2.2242674900483695 ≤ Pb 3 ∧ Pb 3 ≤ 2.2242674903896537 := by
  have hE := E_3_60
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold Pb
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_3_3 : 2.1421069775930597 ≤ S9 3 3 ∧ S9 3 3 ≤ 2.1421069779540582 := by
  have hE := E_3_3
  have hP := X_Pb_3
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S9_4_3 : 2.1167092475192755 ≤ S9 3 4 ∧ S9 3 4 ≤ 2.1167092478849790 := by
  have hE := E_3_4
  have hP := X_Pb_3
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S6_9_3 : 1.8584525670845470 ≤ S6 3 9 ∧ S6 3 9 ≤ 1.8584525675048659 := by
  have hE := E_3_9
  have hP := X_S9_4_3
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S6_10_3 : 1.8347705154584528 ≤ S6 3 10 ∧ S6 3 10 ≤ 1.8347705158845763 := by
  have hE := E_3_10
  have hP := X_S9_4_3
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S3_24_3 : 1.3262932865479946 ≤ S3 3 24 ∧ S3 3 24 ≤ 1.3262932869931810 := by
  have hE := E_3_24
  have hP := X_S6_10_3
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S3_25_3 : 1.3134654802284966 ≤ S3 3 25 ∧ S3 3 25 ≤ 1.3134654806872805 := by
  have hE := E_3_25
  have hP := X_S6_10_3
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D12_3 : 2.2045638576767318 ≤ D12 3 ∧ D12 3 ≤ 2.2045638580194142 := by
  have hE := E_3_1
  have hP := X_Pb_3
  unfold D12
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D9_1_3 : 2.1768693260376168 ≤ D9 3 1 ∧ D9 3 1 ≤ 2.1768693263873029 := by
  have hE := E_3_1
  have hP := X_D12_3
  unfold D9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D6_9_3 : 1.9013925007742041 ≤ D6 3 9 ∧ D6 3 9 ≤ 1.9013925011937119 := by
  have hE := E_3_9
  have hP := X_D9_1_3
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D6_10_3 : 1.8761313675996472 ≤ D6 3 10 ∧ D6 3 10 ≤ 1.8761313680264071 := by
  have hE := E_3_10
  have hP := X_D9_1_3
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D3_24_3 : 1.3431225100385318 ≤ D3 3 24 ∧ D3 3 24 ≤ 1.3431225104970903 := by
  have hE := E_3_24
  have hP := X_D6_10_3
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D3_25_3 : 1.3296758225516180 ≤ D3 3 25 ∧ D3 3 25 ≤ 1.3296758230247280 := by
  have hE := E_3_25
  have hP := X_D6_10_3
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
