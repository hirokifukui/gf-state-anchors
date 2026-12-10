import Marsh.Flow

/-!
# A 16-compartment anchor-paradox certificate (ZHL-16C, air, GF 30/70)

Model: Marsh's maximal-rate limit (travel instantaneous), air (`F_N₂ = 0.79`), water vapour
0.0627 bar, 10 m per bar, stops on a 3 m grid, whole-minute stops, GF line from `GF_lo` at the
anchor to `GF_hi` at the surface. Dive: 21 m for 60 min from surface saturation.

* Standard planner: first stop 9 m (anchor 9), stops 9/6/3 m of 4/10/25 min — 39 min.
* Deep variant: 1 min at 12 m (anchor 12), then the same planner: 0/1/10/25 min — 37 min.

Every whole-minute choice is certified: the stop length `d` passes for all 16 compartments and
`d − 1` (hence every shorter stop) fails for a named off-gassing compartment. Exponentials are
enclosed by Taylor bounds and `0.6931471803 < log 2 < 0.6931471808`.
-/

open Real Finset

namespace Marsh.P16

noncomputable def ht : Fin 16 → ℝ := ![5.0, 8.0, 12.5, 18.5, 27.0, 38.3, 54.3, 77.0, 109.0, 146.0, 187.0, 239.0, 305.0, 390.0, 498.0, 635.0] 
noncomputable def aC : Fin 16 → ℝ := ![1.1696, 1.0, 0.8618, 0.7562, 0.62, 0.5043, 0.441, 0.4, 0.375, 0.35, 0.3295, 0.3065, 0.2835, 0.261, 0.248, 0.2327] 
noncomputable def bC : Fin 16 → ℝ := ![0.5578, 0.6514, 0.7222, 0.7825, 0.8126, 0.8434, 0.8693, 0.891, 0.9092, 0.9222, 0.9319, 0.9403, 0.9477, 0.9544, 0.9602, 0.9653]

noncomputable def kk (i : Fin 16) : ℝ := log 2 / ht i
noncomputable def Pa (z : ℝ) : ℝ := 1 + z / 10
noncomputable def q (z : ℝ) : ℝ := 0.79 * (Pa z - 0.0627)
/-- GF-tolerated tissue pressure (Bühlmann form `M = a + P_a / b`). -/
noncomputable def tol (i : Fin 16) (z g : ℝ) : ℝ := Pa z + g * (aC i + Pa z / bC i - Pa z)
/-- GF line 30/70 for anchor `anc`. -/
noncomputable def gfz (anc z : ℝ) : ℝ := 0.7 + (0.3 - 0.7) * (z / anc)

noncomputable def Pb (i : Fin 16) : ℝ := flow (kk i) (q 21) 60 (q 0)
noncomputable def S9 (i : Fin 16) (t : ℝ) : ℝ := flow (kk i) (q 9) t (Pb i)
noncomputable def S6 (i : Fin 16) (t : ℝ) : ℝ := flow (kk i) (q 6) t (S9 i 4)
noncomputable def S3 (i : Fin 16) (t : ℝ) : ℝ := flow (kk i) (q 3) t (S6 i 10)
noncomputable def D12 (i : Fin 16) : ℝ := flow (kk i) (q 12) 1 (Pb i)
noncomputable def D9 (i : Fin 16) (t : ℝ) : ℝ := flow (kk i) (q 9) t (D12 i)
noncomputable def D6 (i : Fin 16) (t : ℝ) : ℝ := flow (kk i) (q 6) t (D9 i 1)
noncomputable def D3 (i : Fin 16) (t : ℝ) : ℝ := flow (kk i) (q 3) t (D6 i 10)

/-! ### Exponential enclosures -/

noncomputable def Sx (n : ℕ) (y : ℝ) : ℝ := ∑ j ∈ range n, y ^ j / j.factorial
noncomputable def Rx (n : ℕ) (y : ℝ) : ℝ := y ^ n * (n + 1) / (n.factorial * n)

lemma exp_neg_split (x : ℝ) (m : ℕ) (hm : 0 < m) : exp (-x) = exp (-(x / m)) ^ m := by
  rw [← exp_nat_mul]; congr 1; field_simp

theorem exp_neg_upper (c : ℝ) (hc : 0 ≤ c) (m : ℕ) (hm : 0 < m) (n : ℕ) (Eu : ℝ)
    (hS : 0 < Sx n (0.6931471803 * c / m)) (h : (1 / Sx n (0.6931471803 * c / m)) ^ m ≤ Eu) :
    exp (-(log 2 * c)) ≤ Eu := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set yl := 0.6931471803 * c / m
  have hyl : 0 ≤ yl := by positivity
  have hle : yl ≤ log 2 * c / m := by
    apply div_le_div_of_nonneg_right _ hm'.le
    exact mul_le_mul_of_nonneg_right log_two_gt_d9.le hc
  have h1 : Sx n yl ≤ exp (log 2 * c / m) :=
    (Real.sum_le_exp_of_nonneg hyl n).trans (exp_le_exp.mpr hle)
  have h2 : exp (-(log 2 * c / m)) ≤ 1 / Sx n yl := by
    rw [exp_neg, ← one_div]; exact one_div_le_one_div_of_le hS h1
  rw [exp_neg_split _ m hm]
  exact (pow_le_pow_left₀ (exp_pos _).le h2 m).trans h

theorem exp_neg_lower (c : ℝ) (hc : 0 ≤ c) (m : ℕ) (hm : 0 < m) (n : ℕ) (hn : 0 < n) (El : ℝ)
    (hy : 0.6931471808 * c / m ≤ 1)
    (h : El ≤ (1 / (Sx n (0.6931471808 * c / m) + Rx n (0.6931471808 * c / m))) ^ m) :
    El ≤ exp (-(log 2 * c)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set yu := 0.6931471808 * c / m
  have hyu : 0 ≤ yu := by positivity
  have hle : log 2 * c / m ≤ yu := by
    apply div_le_div_of_nonneg_right _ hm'.le
    exact mul_le_mul_of_nonneg_right log_two_lt_d9.le hc
  have h1 : exp (log 2 * c / m) ≤ Sx n yu + Rx n yu := by
    refine (exp_le_exp.mpr hle).trans ?_
    have := Real.exp_bound' hyu hy hn
    simpa [Sx, Rx] using this
  have h2 : 1 / (Sx n yu + Rx n yu) ≤ exp (-(log 2 * c / m)) := by
    rw [exp_neg, ← one_div]; exact one_div_le_one_div_of_le (exp_pos _) h1
  rw [exp_neg_split _ m hm]
  exact h.trans (pow_le_pow_left₀ (by positivity) h2 m)

/-! ### Interval propagation through one constant segment -/

variable {k qz t x xl xu El Eu : ℝ}

lemma flow_upper_pos (hx : x ≤ xu) (hq : qz ≤ xu) (hE : exp (-(k * t)) ≤ Eu) :
    flow k qz t x ≤ qz + (xu - qz) * Eu := by
  unfold flow; have := exp_pos (-(k * t)); nlinarith
lemma flow_upper_neg (hx : x ≤ xu) (hq : xu ≤ qz) (hE : El ≤ exp (-(k * t))) :
    flow k qz t x ≤ qz + (xu - qz) * El := by
  unfold flow; have := exp_pos (-(k * t)); nlinarith
lemma flow_lower_pos (hx : xl ≤ x) (hq : qz ≤ xl) (hE : El ≤ exp (-(k * t))) :
    qz + (xl - qz) * El ≤ flow k qz t x := by
  unfold flow; have := exp_pos (-(k * t)); nlinarith
lemma flow_lower_neg (hx : xl ≤ x) (hq : xl ≤ qz) (hE : exp (-(k * t)) ≤ Eu) :
    qz + (xl - qz) * Eu ≤ flow k qz t x := by
  unfold flow; have := exp_pos (-(k * t)); nlinarith

/-! ### Generated enclosures -/

lemma kk_0 : kk 0 = log 2 / 5.0 := by simp [kk, ht]
lemma E_0_1 : 0.87055056325432814 ≤ exp (-(kk 0 * 1)) ∧ exp (-(kk 0 * 1)) ≤ 0.87055056334138381 := by
  rw [kk_0, show log 2 / 5.0 * 1 = log 2 * (1 / 5.0) by ring]
  refine ⟨exp_neg_lower (1 / 5.0) (by norm_num) 1 (by norm_num) 10 (by norm_num) _ (by norm_num) (by simp only [Sx, Rx, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]; norm_num),
    exp_neg_upper (1 / 5.0) (by norm_num) 1 (by norm_num) 10 _ (by simp only [Sx, Rx, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]; norm_num) (by simp only [Sx, Rx, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]; norm_num)⟩
lemma E_0_3 : 0.65975395529029125 ≤ exp (-(kk 0 * 3)) ∧ exp (-(kk 0 * 3)) ≤ 0.65975395550864239 := by
  rw [kk_0, show log 2 / 5.0 * 3 = log 2 * (3 / 5.0) by ring]
  refine ⟨exp_neg_lower (3 / 5.0) (by norm_num) 1 (by norm_num) 10 (by norm_num) _ (by norm_num) (by simp only [Sx, Rx, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]; norm_num),
    exp_neg_upper (3 / 5.0) (by norm_num) 1 (by norm_num) 10 _ (by simp only [Sx, Rx, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]; norm_num) (by simp only [Sx, Rx, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]; norm_num)⟩
lemma E_0_4 : 0.57434917738816954 ≤ exp (-(kk 0 * 4)) ∧ exp (-(kk 0 * 4)) ≤ 0.57434917761861762 := by
  rw [kk_0, show log 2 / 5.0 * 4 = log 2 * (4 / 5.0) by ring]
  refine ⟨exp_neg_lower (4 / 5.0) (by norm_num) 2 (by norm_num) 10 (by norm_num) _ (by norm_num) (by simp only [Sx, Rx, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]; norm_num),
    exp_neg_upper (4 / 5.0) (by norm_num) 2 (by norm_num) 10 _ (by simp only [Sx, Rx, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]; norm_num) (by simp only [Sx, Rx, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]; norm_num)⟩
lemma E_0_9 : 0.28717458862369592 ≤ exp (-(kk 0 * 9)) ∧ exp (-(kk 0 * 9)) ≤ 0.28717458890882447 := by
  rw [kk_0, show log 2 / 5.0 * 9 = log 2 * (9 / 5.0) by ring]
  refine ⟨exp_neg_lower (9 / 5.0) (by norm_num) 3 (by norm_num) 10 (by norm_num) _ (by norm_num) (by simp only [Sx, Rx, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]; norm_num),
    exp_neg_upper (9 / 5.0) (by norm_num) 3 (by norm_num) 10 _ (by simp only [Sx, Rx, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]; norm_num) (by simp only [Sx, Rx, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]; norm_num)⟩
lemma E_0_10 : 0.24999999987671751 ≤ exp (-(kk 0 * 10)) ∧ exp (-(kk 0 * 10)) ≤ 0.25000000019030129 := by
  rw [kk_0, show log 2 / 5.0 * 10 = log 2 * (10 / 5.0) by ring]
  refine ⟨exp_neg_lower (10 / 5.0) (by norm_num) 3 (by norm_num) 10 (by norm_num) _ (by norm_num) (by simp only [Sx, Rx, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]; norm_num),
    exp_neg_upper (10 / 5.0) (by norm_num) 3 (by norm_num) 10 _ (by simp only [Sx, Rx, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]; norm_num) (by simp only [Sx, Rx, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]; norm_num)⟩
lemma E_0_24 : 0.035896823550901189 ≤ exp (-(kk 0 * 24)) ∧ exp (-(kk 0 * 24)) ≤ 0.035896823664917969 := by
  rw [kk_0, show log 2 / 5.0 * 24 = log 2 * (24 / 5.0) by ring]
  refine ⟨exp_neg_lower (24 / 5.0) (by norm_num) 7 (by norm_num) 10 (by norm_num) _ (by norm_num) (by simp only [Sx, Rx, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]; norm_num),
    exp_neg_upper (24 / 5.0) (by norm_num) 7 (by norm_num) 10 _ (by simp only [Sx, Rx, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]; norm_num) (by simp only [Sx, Rx, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]; norm_num)⟩
lemma E_0_25 : 0.031249999960765990 ≤ exp (-(kk 0 * 25)) ∧ exp (-(kk 0 * 25)) ≤ 0.031250000074661947 := by
  rw [kk_0, show log 2 / 5.0 * 25 = log 2 * (25 / 5.0) by ring]
  refine ⟨exp_neg_lower (25 / 5.0) (by norm_num) 7 (by norm_num) 10 (by norm_num) _ (by norm_num) (by simp only [Sx, Rx, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]; norm_num),
    exp_neg_upper (25 / 5.0) (by norm_num) 7 (by norm_num) 10 _ (by simp only [Sx, Rx, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]; norm_num) (by simp only [Sx, Rx, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]; norm_num)⟩
lemma E_0_60 : 0.00024414062426714380 ≤ exp (-(kk 0 * 60)) ∧ exp (-(kk 0 * 60)) ≤ 0.00024414062633845114 := by
  rw [kk_0, show log 2 / 5.0 * 60 = log 2 * (60 / 5.0) by ring]
  refine ⟨exp_neg_lower (60 / 5.0) (by norm_num) 17 (by norm_num) 10 (by norm_num) _ (by norm_num) (by simp only [Sx, Rx, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]; norm_num),
    exp_neg_upper (60 / 5.0) (by norm_num) 17 (by norm_num) 10 _ (by simp only [Sx, Rx, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]; norm_num) (by simp only [Sx, Rx, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]; norm_num)⟩
lemma X_Pb_0 : 2.3990619707009045 ≤ Pb 0 ∧ Pb 0 ≤ 2.3990619707043409 := by
  have hE := E_0_60
  have hP := (⟨le_rfl, le_rfl⟩ : q 0 ≤ q 0 ∧ q 0 ≤ q 0)
  unfold Pb
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_neg hP.1 (by norm_num [q, Pa]) hE.2),
    le_trans (flow_upper_neg hP.2 (by norm_num [q, Pa]) hE.1) (by norm_num [q, Pa])⟩
lemma X_S9_3_0 : 2.0766465299331093 ≤ S9 0 3 ∧ S9 0 3 ≤ 2.0766465301422851 := by
  have hE := E_0_3
  have hP := X_Pb_0
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S9_4_0 : 1.9957173919192311 ≤ S9 0 4 ∧ S9 0 4 ≤ 1.9957173921395763 := by
  have hE := E_0_4
  have hP := X_Pb_0
  unfold S9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S6_9_0 : 1.4388222599115064 ≤ S6 0 9 ∧ S6 0 9 ≤ 1.4388222601975408 := by
  have hE := E_0_9
  have hP := X_S9_4_0
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S6_10_0 : 1.4097795978834932 ≤ S6 0 10 ∧ S6 0 10 ≤ 1.4097795981835671 := by
  have hE := E_0_10
  have hP := X_S9_4_0
  unfold S6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S3_24_0 : 0.99298564904505545 ≤ S3 0 24 ∧ S3 0 24 ≤ 0.99298564910511805 := by
  have hE := E_0_24
  have hP := X_S6_10_0
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_S3_25_0 : 0.99097676866689780 ≤ S3 0 25 ∧ S3 0 25 ≤ 0.99097676872551378 := by
  have hE := E_0_25
  have hP := X_S6_10_0
  unfold S3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D12_0 : 2.3070758519893652 ≤ D12 0 ∧ D12 0 ≤ 2.3070758520542181 := by
  have hE := E_0_1
  have hP := X_Pb_0
  unfold D12
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D9_1_0 : 2.1963177680247309 ≤ D9 0 1 ∧ D9 0 1 ≤ 2.1963177681556743 := by
  have hE := E_0_1
  have hP := X_D12_0
  unfold D9
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D6_9_0 : 1.4964295903973619 ≤ D6 0 9 ∧ D6 0 9 ≤ 1.4964295907149193 := by
  have hE := E_0_9
  have hP := X_D9_1_0
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D6_10_0 : 1.4599296918851377 ≤ D6 0 10 ∧ D6 0 10 ≤ 1.4599296922257661 := by
  have hE := E_0_10
  have hP := X_D9_1_0
  unfold D6
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D3_24_0 : 0.99478587812049359 ≤ D3 0 24 ∧ D3 0 24 ≤ 0.99478587818772992 := by
  have hE := E_0_24
  have hP := X_D6_10_0
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩
lemma X_D3_25_0 : 0.99254395910248160 ≤ D3 0 25 ∧ D3 0 25 ≤ 0.99254395916807680 := by
  have hE := E_0_25
  have hP := X_D6_10_0
  unfold D3
  exact ⟨le_trans (by norm_num [q, Pa]) (flow_lower_pos hP.1 (by norm_num [q, Pa]) hE.1),
    le_trans (flow_upper_pos hP.2 (by norm_num [q, Pa]) hE.2) (by norm_num [q, Pa])⟩

end Marsh.P16
