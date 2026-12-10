import Marsh.BTCore

open Real

namespace Marsh.P16

lemma kkb_10 : kk 10 = log 2 / 187 := by simp [kk, ht]
lemma Eb_10_2 : 0.99261407218668583 ≤ exp (-(kk 10 * 2)) ∧ exp (-(kk 10 * 2)) ≤ 0.99261407219199394 := by
  rw [kkb_10, show log 2 / 187 * 2 = log 2 * (2 / 187) by ring]
  exact ⟨exp_neg_lower (2 / 187) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.99261407218668583 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (2 / 187) (by norm_num) 1 (by norm_num) 10 0.99261407219199394 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_10_3 : 0.98894159050594762 ≤ exp (-(kk 10 * 3)) ∧ exp (-(kk 10 * 3)) ≤ 0.98894159051388032 := by
  rw [kkb_10, show log 2 / 187 * 3 = log 2 * (3 / 187) by ring]
  exact ⟨exp_neg_lower (3 / 187) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.98894159050594762 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (3 / 187) (by norm_num) 1 (by norm_num) 10 0.98894159051388032 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_10_6 : 0.97800546943243339 ≤ exp (-(kk 10 * 6)) ∧ exp (-(kk 10 * 6)) ≤ 0.97800546944812333 := by
  rw [kkb_10, show log 2 / 187 * 6 = log 2 * (6 / 187) by ring]
  exact ⟨exp_neg_lower (6 / 187) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.97800546943243339 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (6 / 187) (by norm_num) 1 (by norm_num) 10 0.97800546944812333 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_10_7 : 0.97438703677991215 ≤ exp (-(kk 10 * 7)) ∧ exp (-(kk 10 * 7)) ≤ 0.97438703679814935 := by
  rw [kkb_10, show log 2 / 187 * 7 = log 2 * (7 / 187) by ring]
  exact ⟨exp_neg_lower (7 / 187) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.97438703677991215 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (7 / 187) (by norm_num) 1 (by norm_num) 10 0.97438703679814935 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_10_15 : 0.94591738818772915 ≤ exp (-(kk 10 * 15)) ∧ exp (-(kk 10 * 15)) ≤ 0.94591738822566703 := by
  rw [kkb_10, show log 2 / 187 * 15 = log 2 * (15 / 187) by ring]
  exact ⟨exp_neg_lower (15 / 187) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.94591738818772915 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (15 / 187) (by norm_num) 1 (by norm_num) 10 0.94591738822566703 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_10_16 : 0.94241767528122321 ≤ exp (-(kk 10 * 16)) ∧ exp (-(kk 10 * 16)) ≤ 0.94241767532154055 := by
  rw [kkb_10, show log 2 / 187 * 16 = log 2 * (16 / 187) by ring]
  exact ⟨exp_neg_lower (16 / 187) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.94241767528122321 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (16 / 187) (by norm_num) 1 (by norm_num) 10 0.94241767532154055 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_10_29 : 0.89808243804174763 ≤ exp (-(kk 10 * 29)) ∧ exp (-(kk 10 * 29)) ≤ 0.89808243811138510 := by
  rw [kkb_10, show log 2 / 187 * 29 = log 2 * (29 / 187) by ring]
  exact ⟨exp_neg_lower (29 / 187) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.89808243804174763 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (29 / 187) (by norm_num) 1 (by norm_num) 10 0.89808243811138510 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_10_30 : 0.89475970527589508 ≤ exp (-(kk 10 * 30)) ∧ exp (-(kk 10 * 30)) ≤ 0.89475970534766733 := by
  rw [kkb_10, show log 2 / 187 * 30 = log 2 * (30 / 187) by ring]
  exact ⟨exp_neg_lower (30 / 187) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.89475970527589508 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (30 / 187) (by norm_num) 1 (by norm_num) 10 0.89475970534766733 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_10_31 : 0.89144926598396609 ≤ exp (-(kk 10 * 31)) ∧ exp (-(kk 10 * 31)) ≤ 0.89144926605785637 := by
  rw [kkb_10, show log 2 / 187 * 31 = log 2 * (31 / 187) by ring]
  exact ⟨exp_neg_lower (31 / 187) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.89144926598396609 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (31 / 187) (by norm_num) 1 (by norm_num) 10 0.89144926605785637 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_10_32 : 0.88815107468246506 ≤ exp (-(kk 10 * 32)) ∧ exp (-(kk 10 * 32)) ≤ 0.88815107475845674 := by
  rw [kkb_10, show log 2 / 187 * 32 = log 2 * (32 / 187) by ring]
  exact ⟨exp_neg_lower (32 / 187) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.88815107468246506 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (32 / 187) (by norm_num) 1 (by norm_num) 10 0.88815107475845674 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_10_71 : 0.76860851022637112 ≤ exp (-(kk 10 * 71)) ∧ exp (-(kk 10 * 71)) ≤ 0.76860851037256884 := by
  rw [kkb_10, show log 2 / 187 * 71 = log 2 * (71 / 187) by ring]
  exact ⟨exp_neg_lower (71 / 187) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.76860851022637112 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (71 / 187) (by norm_num) 1 (by norm_num) 10 0.76860851037256884 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Eb_10_72 : 0.76576480615994551 ≤ exp (-(kk 10 * 72)) ∧ exp (-(kk 10 * 72)) ≤ 0.76576480630769131 := by
  rw [kkb_10, show log 2 / 187 * 72 = log 2 * (72 / 187) by ring]
  exact ⟨exp_neg_lower (72 / 187) (by norm_num) 1 (by norm_num) 10 (by norm_num) 0.76576480615994551 (by norm_num) (by rw [Sx10, Rx10]; norm_num),
    exp_neg_upper (72 / 187) (by norm_num) 1 (by norm_num) 10 0.76576480630769131 (by rw [Sx10]; norm_num) (by rw [Sx10]; norm_num)⟩
lemma Xb_B71_10 : 1.1243454812919082 ≤ B71 10 ∧ B71 10 ≤ 1.1243454815344504 := by
  have hE := Eb_10_71
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B71
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A9_6_10 : 1.1315403655293096 ≤ A9 10 6 ∧ A9 10 6 ≤ 1.1315403657716498 := by
  have hE := Eb_10_6
  have hP := Xb_B71_10
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A9_7_10 : 1.1327240327131120 ≤ A9 10 7 ∧ A9 10 7 ≤ 1.1327240329554079 := by
  have hE := Eb_10_7
  have hP := Xb_B71_10
  unfold A9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A6_15_10 : 1.1371449058781707 ≤ A6 10 15 ∧ A6 10 15 ≤ 1.1371449061104639 := by
  have hE := Eb_10_15
  have hP := Xb_A9_7_10
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A6_16_10 : 1.1374309827956062 ≤ A6 10 16 ∧ A6 10 16 ≤ 1.1374309830272459 := by
  have hE := Eb_10_16
  have hP := Xb_A9_7_10
  unfold A6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_A3_29_10 : 1.1211278436679461 ≤ A3 10 29 ∧ A3 10 29 ≤ 1.1211278438871173 := by
  have hE := Eb_10_29
  have hP := Xb_A6_16_10
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_A3_30_10 : 1.1205963261009549 ≤ A3 10 30 ∧ A3 10 30 ≤ 1.1205963263196978 := by
  have hE := Eb_10_30
  have hP := Xb_A6_16_10
  unfold A3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_B72_10 : 1.1290631863355401 ≤ B72 10 ∧ B72 10 ≤ 1.1290631865806504 := by
  have hE := Eb_10_72
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold B72
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C9_2_10 : 1.1314444376282916 ≤ C9 10 2 ∧ C9 10 2 ≤ 1.1314444378733030 := by
  have hE := Eb_10_2
  have hP := Xb_B72_10
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C9_3_10 : 1.1326284597269283 ≤ C9 10 3 ∧ C9 10 3 ≤ 1.1326284599718857 := by
  have hE := Eb_10_3
  have hP := Xb_B72_10
  unfold C9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C6_15_10 : 1.1370545017286949 ≤ C6 10 15 ∧ C6 10 15 ≤ 1.1370545019635092 := by
  have hE := Eb_10_15
  have hP := Xb_C9_3_10
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C6_16_10 : 1.1373409131241434 ≤ C6 10 16 ∧ C6 10 16 ≤ 1.1373409133582952 := by
  have hE := Eb_10_16
  have hP := Xb_C9_3_10
  unfold C6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma Xb_C3_31_10 : 1.1199864825045019 ≤ C3 10 31 ∧ C3 10 31 ≤ 1.1199864827250496 := by
  have hE := Eb_10_31
  have hP := Xb_C6_16_10
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma Xb_C3_32_10 : 1.1194591877548990 ≤ C3 10 32 ∧ C3 10 32 ≤ 1.1194591879750103 := by
  have hE := Eb_10_32
  have hP := Xb_C6_16_10
  unfold C3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
end Marsh.P16
