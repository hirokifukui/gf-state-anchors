import Marsh.P16Core

open Real

namespace Marsh.P16

lemma kk_6 : kk 6 = log 2 / (543/10) := by simp [kk, ht]
lemma E_6_1 : 0.98731598739297503 ≤ exp (-(kk 6 * 1)) ∧ exp (-(kk 6 * 1)) ≤ 0.98731598740206635 := by
  rw [kk_6, show log 2 / (543/10) * 1 = log 2 * (1 / (543/10)) by ring]
  refine ⟨exp_neg_lower (1 / (543/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98731598739297503 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (1 / (543/10)) (by norm_num) 1 (by norm_num) 10 0.98731598740206635 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_6_3 : 0.96242857404945629 ≤ exp (-(kk 6 * 3)) ∧ exp (-(kk 6 * 3)) ≤ 0.96242857407604272 := by
  rw [kk_6, show log 2 / (543/10) * 3 = log 2 * (3 / (543/10)) by ring]
  refine ⟨exp_neg_lower (3 / (543/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.96242857404945629 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / (543/10)) (by norm_num) 1 (by norm_num) 10 0.96242857407604272 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_6_4 : 0.95022111788285192 ≤ exp (-(kk 6 * 4)) ∧ exp (-(kk 6 * 4)) ≤ 0.95022111791785087 := by
  rw [kk_6, show log 2 / (543/10) * 4 = log 2 * (4 / (543/10)) by ring]
  refine ⟨exp_neg_lower (4 / (543/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.95022111788285192 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (4 / (543/10)) (by norm_num) 1 (by norm_num) 10 0.95022111791785087 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_6_9 : 0.89146752201470971 ≤ exp (-(kk 6 * 9)) ∧ exp (-(kk 6 * 9)) ≤ 0.89146752208858834 := by
  rw [kk_6, show log 2 / (543/10) * 9 = log 2 * (9 / (543/10)) by ring]
  refine ⟨exp_neg_lower (9 / (543/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.89146752201470971 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (9 / (543/10)) (by norm_num) 1 (by norm_num) 10 0.89146752208858834 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_6_10 : 0.88016013672672181 ≤ exp (-(kk 6 * 10)) ∧ exp (-(kk 6 * 10)) ≤ 0.88016013680776815 := by
  rw [kk_6, show log 2 / (543/10) * 10 = log 2 * (10 / (543/10)) by ring]
  refine ⟨exp_neg_lower (10 / (543/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.88016013672672181 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (10 / (543/10)) (by norm_num) 1 (by norm_num) 10 0.88016013680776815 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_6_24 : 0.73611906898274015 ≤ exp (-(kk 6 * 24)) ∧ exp (-(kk 6 * 24)) ≤ 0.73611906914661485 := by
  rw [kk_6, show log 2 / (543/10) * 24 = log 2 * (24 / (543/10)) by ring]
  refine ⟨exp_neg_lower (24 / (543/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.73611906898274015 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (24 / (543/10)) (by norm_num) 1 (by norm_num) 10 0.73611906914661485 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_6_25 : 0.72678212543145634 ≤ exp (-(kk 6 * 25)) ∧ exp (-(kk 6 * 25)) ≤ 0.72678212560051773 := by
  rw [kk_6, show log 2 / (543/10) * 25 = log 2 * (25 / (543/10)) by ring]
  refine ⟨exp_neg_lower (25 / (543/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.72678212543145634 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (25 / (543/10)) (by norm_num) 1 (by norm_num) 10 0.72678212560051773 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma E_6_60 : 0.46491137308643544 ≤ exp (-(kk 6 * 60)) ∧ exp (-(kk 6 * 60)) ≤ 0.46491137335632975 := by
  rw [kk_6, show log 2 / (543/10) * 60 = log 2 * (60 / (543/10)) by ring]
  refine ⟨exp_neg_lower (60 / (543/10)) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.46491137308643544 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (60 / (543/10)) (by norm_num) 2 (by norm_num) 10 0.46491137335632975 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma X_Pb_6 : 1.6281790316018489 ≤ Pb 6 ∧ Pb 6 ≤ 1.6281790320496037 := by
  have hE := E_6_60
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold Pb
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_3_6 : 1.6215397085919498 ≤ S9 6 3 ∧ S9 6 3 ≤ 1.6215397090275801 := by
  have hE := E_6_3
  have hP := X_Pb_6
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S9_4_6 : 1.6193825042120587 ≤ S9 6 4 ∧ S9 6 4 ≤ 1.6193825046437096 := by
  have hE := E_6_4
  have hP := X_Pb_6
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S6_9_6 : 1.5754360211652607 ≤ S6 6 9 ∧ S6 6 9 ≤ 1.5754360215799781 := by
  have hE := E_6_9
  have hP := X_S9_4_6
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S6_10_6 : 1.5708574855500550 ≤ S6 6 10 ∧ S6 6 10 ≤ 1.5708574859627940 := by
  have hE := E_6_10
  have hP := X_S9_4_6
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S3_24_6 : 1.4142730517663226 ≤ S3 6 24 ∧ S3 6 24 ≤ 1.4142730521673894 := by
  have hE := E_6_24
  have hP := X_S6_10_6
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S3_25_6 : 1.4087325982988728 ≤ S3 6 25 ∧ S3 6 25 ≤ 1.4087325986991637 := by
  have hE := E_6_25
  have hP := X_S6_10_6
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D12_6 : 1.6289437249525148 ≤ D12 6 ∧ D12 6 ≤ 1.6289437253951385 := by
  have hE := E_6_1
  have hP := X_Pb_6
  unfold D12
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_D9_1_6 : 1.6266926079357635 ≤ D9 6 1 ∧ D9 6 1 ≤ 1.6266926083743866 := by
  have hE := E_6_1
  have hP := X_D12_6
  unfold D9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D6_9_6 : 1.5819527412175023 ≤ D6 6 9 ∧ D6 6 9 ≤ 1.5819527416389753 := by
  have hE := E_6_9
  have hP := X_D9_1_6
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D6_10_6 : 1.5772915474429976 ≤ D6 6 10 ∧ D6 6 10 ≤ 1.5772915478624656 := by
  have hE := E_6_10
  have hP := X_D9_1_6
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D3_24_6 : 1.4190092874167328 ≤ D3 6 24 ∧ D3 6 24 ≤ 1.4190092878238074 := by
  have hE := E_6_24
  have hP := X_D6_10_6
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D3_25_6 : 1.4134087594765832 ≤ D3 6 25 ∧ D3 6 25 ≤ 1.4134087598828523 := by
  have hE := E_6_25
  have hP := X_D6_10_6
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
