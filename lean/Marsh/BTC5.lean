import Marsh.BTCore

open Real

namespace Marsh.P16

lemma kkb_5 : kk 5 = log 2 / (383/10) := by simp [kk, ht]
lemma Eb_5_2 : 0.96445155573075368 ≤ exp (-(kk 5 * 2)) ∧ exp (-(kk 5 * 2)) ≤ 0.96445155575593519 := by
  rw [kkb_5, show log 2 / (383/10) * 2 = log 2 * (2 / (383/10)) by ring]
  exact ⟨exp_neg_lower (2 / (383/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.96445155573075368 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (2 / (383/10)) (by norm_num) 1 (by norm_num) 10 0.96445155575593519 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_5_3 : 0.94715406380452610 ≤ exp (-(kk 5 * 3)) ∧ exp (-(kk 5 * 3)) ≤ 0.94715406384162092 := by
  rw [kkb_5, show log 2 / (383/10) * 3 = log 2 * (3 / (383/10)) by ring]
  exact ⟨exp_neg_lower (3 / (383/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.94715406380452610 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / (383/10)) (by norm_num) 1 (by norm_num) 10 0.94715406384162092 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_5_6 : 0.89710082058142830 ≤ exp (-(kk 5 * 6)) ∧ exp (-(kk 5 * 6)) ≤ 0.89710082065169736 := by
  rw [kkb_5, show log 2 / (383/10) * 6 = log 2 * (6 / (383/10)) by ring]
  exact ⟨exp_neg_lower (6 / (383/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.89710082058142830 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (6 / (383/10)) (by norm_num) 1 (by norm_num) 10 0.89710082065169736 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_5_7 : 0.88101126781041130 ≤ exp (-(kk 5 * 7)) ∧ exp (-(kk 5 * 7)) ≤ 0.88101126789092172 := by
  rw [kkb_5, show log 2 / (383/10) * 7 = log 2 * (7 / (383/10)) by ring]
  exact ⟨exp_neg_lower (7 / (383/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.88101126781041130 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (7 / (383/10)) (by norm_num) 1 (by norm_num) 10 0.88101126789092172 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_5_15 : 0.76226000751769817 ≤ exp (-(kk 5 * 15)) ∧ exp (-(kk 5 * 15)) ≤ 0.76226000766734864 := by
  rw [kkb_5, show log 2 / (383/10) * 15 = log 2 * (15 / (383/10)) by ring]
  exact ⟨exp_neg_lower (15 / (383/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.76226000751769817 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (15 / (383/10)) (by norm_num) 1 (by norm_num) 10 0.76226000766734864 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_5_16 : 0.74858883217726987 ≤ exp (-(kk 5 * 16)) ∧ exp (-(kk 5 * 16)) ≤ 0.74858883233433710 := by
  rw [kkb_5, show log 2 / (383/10) * 16 = log 2 * (16 / (383/10)) by ring]
  exact ⟨exp_neg_lower (16 / (383/10)) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.74858883217726987 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (16 / (383/10)) (by norm_num) 1 (by norm_num) 10 0.74858883233433710 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_5_29 : 0.59165162361191465 ≤ exp (-(kk 5 * 29)) ∧ exp (-(kk 5 * 29)) ≤ 0.59165162383633537 := by
  rw [kkb_5, show log 2 / (383/10) * 29 = log 2 * (29 / (383/10)) by ring]
  exact ⟨exp_neg_lower (29 / (383/10)) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.59165162361191465 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (29 / (383/10)) (by norm_num) 2 (by norm_num) 10 0.59165162383633537 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_5_30 : 0.58104031906088127 ≤ exp (-(kk 5 * 30)) ∧ exp (-(kk 5 * 30)) ≤ 0.58104031928902641 := by
  rw [kkb_5, show log 2 / (383/10) * 30 = log 2 * (30 / (383/10)) by ring]
  exact ⟨exp_neg_lower (30 / (383/10)) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.58104031906088127 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (30 / (383/10)) (by norm_num) 2 (by norm_num) 10 0.58104031928902641 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_5_31 : 0.57061932884311277 ≤ exp (-(kk 5 * 31)) ∧ exp (-(kk 5 * 31)) ≤ 0.57061932907483070 := by
  rw [kkb_5, show log 2 / (383/10) * 31 = log 2 * (31 / (383/10)) by ring]
  exact ⟨exp_neg_lower (31 / (383/10)) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.57061932884311277 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (31 / (383/10)) (by norm_num) 2 (by norm_num) 10 0.57061932907483070 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_5_32 : 0.56038523966052871 ≤ exp (-(kk 5 * 32)) ∧ exp (-(kk 5 * 32)) ≤ 0.56038523989568626 := by
  rw [kkb_5, show log 2 / (383/10) * 32 = log 2 * (32 / (383/10)) by ring]
  exact ⟨exp_neg_lower (32 / (383/10)) (by norm_num) 2 (by norm_num) 10 (by norm_num) 0.56038523966052871 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (32 / (383/10)) (by norm_num) 2 (by norm_num) 10 0.56038523989568626 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_5_71 : 0.27666539287363513 ≤ exp (-(kk 5 * 71)) ∧ exp (-(kk 5 * 71)) ≤ 0.27666539316414092 := by
  rw [kkb_5, show log 2 / (383/10) * 71 = log 2 * (71 / (383/10)) by ring]
  exact ⟨exp_neg_lower (71 / (383/10)) (by norm_num) 3 (by norm_num) 10 (by norm_num) 0.27666539287363513 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (71 / (383/10)) (by norm_num) 3 (by norm_num) 10 0.27666539316414092 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_5_72 : 0.27170338376981555 ≤ exp (-(kk 5 * 72)) ∧ exp (-(kk 5 * 72)) ≤ 0.27170338406344892 := by
  rw [kkb_5, show log 2 / (383/10) * 72 = log 2 * (72 / (383/10)) by ring]
  exact ⟨exp_neg_lower (72 / (383/10)) (by norm_num) 3 (by norm_num) 10 (by norm_num) 0.27170338376981555 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (72 / (383/10)) (by norm_num) 3 (by norm_num) 10 0.27170338406344892 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Xb_B71_5 : 1.9404791127406902 ≤ B71 5 ∧ B71 5 ≤ 1.9404791132226394 := by
  have hE := Eb_5_71
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B71
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A9_6_5 : 1.8901601676139311 ≤ A9 5 6 ∧ A9 5 6 ≤ 1.8901601680806506 := by
  have hE := Eb_5_6
  have hP := Xb_B71_5
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A9_7_5 : 1.8822921814203232 ≤ A9 5 7 ∧ A9 5 7 ≤ 1.8822921818842966 := by
  have hE := Eb_5_7
  have hP := Xb_B71_5
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A6_15_5 : 1.7235234278099637 ≤ A6 5 15 ∧ A6 5 15 ≤ 1.7235234282635725 := by
  have hE := Eb_5_15
  have hP := Xb_A9_7_5
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A6_16_5 : 1.7143934726580131 ≤ A6 5 16 ∧ A6 5 16 ≤ 1.7143934731102319 := by
  have hE := Eb_5_16
  have hP := Xb_A9_7_5
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A3_29_5 : 1.4134707440307146 ≤ A3 5 29 ∧ A3 5 29 ≤ 1.4134707444636523 := by
  have hE := Eb_5_29
  have hP := Xb_A6_16_5
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A3_30_5 : 1.4056509927976217 ≤ A3 5 30 ∧ A3 5 30 ≤ 1.4056509932285053 := by
  have hE := Eb_5_30
  have hP := Xb_A6_16_5
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_B72_5 : 1.9487110858387382 ≤ B72 5 ∧ B72 5 ≤ 1.9487110863258761 := by
  have hE := Eb_5_72
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B72
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C9_2_5 : 1.9310348321650874 ≤ C9 5 2 ∧ C9 5 2 ≤ 1.9310348326474298 := by
  have hE := Eb_5_2
  have hP := Xb_B72_5
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C9_3_5 : 1.9224337566049274 ≤ C9 5 3 ∧ C9 5 3 ≤ 1.9224337570847674 := by
  have hE := Eb_5_3
  have hP := Xb_B72_5
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C6_15_5 : 1.7541217452119523 ≤ C6 5 15 ∧ C6 5 15 ≤ 1.7541217456836628 := by
  have hE := Eb_5_15
  have hP := Xb_C9_3_5
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C6_16_5 : 1.7444430075472120 ≤ C6 5 16 ∧ C6 5 16 ≤ 1.7444430080176134 := by
  have hE := Eb_5_16
  have hP := Xb_C9_3_5
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C3_31_5 : 1.4151183346653603 ≤ C3 5 31 ∧ C3 5 31 ≤ 1.4151183351115026 := by
  have hE := Eb_5_31
  have hP := Xb_C6_16_5
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C3_32_5 : 1.4072690338032198 ≤ C3 5 32 ∧ C3 5 32 ≤ 1.4072690342471861 := by
  have hE := Eb_5_32
  have hP := Xb_C6_16_5
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
