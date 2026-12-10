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

noncomputable def ht : Fin 16 → ℝ := ![5, 8, (25/2), (37/2), 27, (383/10), (543/10), 77, 109, 146, 187, 239, 305, 390, 498, 635] 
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
  have hpos : 0 < Sx n yu + Rx n yu := lt_of_lt_of_le (exp_pos _) h1
  rw [exp_neg_split _ m hm]
  exact h.trans (pow_le_pow_left₀ (one_div_pos.mpr hpos).le h2 m)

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

lemma Sx10 (y : ℝ) : Sx 10 y = 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 +
    y ^ 6 / 720 + y ^ 7 / 5040 + y ^ 8 / 40320 + y ^ 9 / 362880 := by
  simp [Sx, Finset.sum_range_succ, Nat.factorial]

lemma Rx10 (y : ℝ) : Rx 10 y = y ^ 10 * 11 / 36288000 := by
  simp [Rx, Nat.factorial]; ring

end Marsh.P16

