import Mathlib

/-!
# Marsh (arXiv:2510.17551v5) — calculus facts

* Proposition 10.3: the two-level bounce is unimodal in the rate `k`,
  with maximiser `k*` and closed-form maximum.
* One-compartment exact dwell: the dwell quadratic has a root above the ceiling.
* Counterexample numerics (r₀ and the risk bound).
-/

open Real Set

namespace Marsh

/-! ### Bounce: unimodality in the rate -/

/-- Terminal pressure after the bounce `[⟨qb,tb⟩, ⟨qs,ta⟩]` (see `bounce_terminal`). -/
noncomputable def bounceP (qb tb qs ta p0 k : ℝ) : ℝ :=
  qs + (qb - qs) * exp (-(k * ta)) + (p0 - qb) * exp (-(k * (ta + tb)))

/-- The bracket that carries the sign of `∂P/∂k`. -/
noncomputable def bounceG (qb tb qs ta p0 k : ℝ) : ℝ :=
  (ta + tb) * (qb - p0) * exp (-(k * tb)) - ta * (qb - qs)

lemma hasDerivAt_exp_neg_mul (c k : ℝ) :
    HasDerivAt (fun k => exp (-(k * c))) (-c * exp (-(k * c))) k := by
  have h := (((hasDerivAt_id k).mul_const c).neg).exp
  convert h using 1; simp; ring

theorem hasDerivAt_bounceP (qb tb qs ta p0 k : ℝ) :
    HasDerivAt (bounceP qb tb qs ta p0)
      (exp (-(k * ta)) * bounceG qb tb qs ta p0 k) k := by
  have h1 := (hasDerivAt_exp_neg_mul ta k).const_mul (qb - qs)
  have h2 := (hasDerivAt_exp_neg_mul (ta + tb) k).const_mul (p0 - qb)
  have h := (h1.const_add qs).add h2
  unfold bounceP bounceG
  convert h using 1
  rw [show -(k * (ta + tb)) = -(k * ta) + -(k * tb) by ring, exp_add]
  ring

/-- The rate maximising the terminal pressure. -/
noncomputable def kStar (qb tb qs ta p0 : ℝ) : ℝ :=
  log ((ta + tb) * (qb - p0) / (ta * (qb - qs))) / tb

section bounce
variable {qb tb qs ta p0 : ℝ}

lemma exp_kStar (htb : 0 < tb) (hA : 0 < (ta + tb) * (qb - p0)) (hB : 0 < ta * (qb - qs)) :
    exp (-(kStar qb tb qs ta p0 * tb)) = ta * (qb - qs) / ((ta + tb) * (qb - p0)) := by
  unfold kStar
  rw [div_mul_cancel₀ _ htb.ne', exp_neg, exp_log (div_pos hA hB), inv_div]

lemma bounceG_kStar (htb : 0 < tb) (hA : 0 < (ta + tb) * (qb - p0))
    (hB : 0 < ta * (qb - qs)) : bounceG qb tb qs ta p0 (kStar qb tb qs ta p0) = 0 := by
  unfold bounceG
  rw [exp_kStar htb hA hB]
  generalize (ta + tb) * (qb - p0) = A at hA ⊢
  have hA0 : A ≠ 0 := hA.ne'
  field_simp; ring

lemma bounceG_strictAnti (htb : 0 < tb) (hA : 0 < (ta + tb) * (qb - p0)) :
    StrictAnti (bounceG qb tb qs ta p0) := by
  intro a b hab
  unfold bounceG
  have : exp (-(b * tb)) < exp (-(a * tb)) := exp_lt_exp.mpr (by nlinarith)
  nlinarith

theorem bounceG_pos (htb : 0 < tb) (hA : 0 < (ta + tb) * (qb - p0))
    (hB : 0 < ta * (qb - qs)) {k : ℝ} (hk : k < kStar qb tb qs ta p0) :
    0 < bounceG qb tb qs ta p0 k := by
  have := bounceG_strictAnti (qs := qs) htb hA hk
  rwa [bounceG_kStar htb hA hB] at this

theorem bounceG_neg (htb : 0 < tb) (hA : 0 < (ta + tb) * (qb - p0))
    (hB : 0 < ta * (qb - qs)) {k : ℝ} (hk : kStar qb tb qs ta p0 < k) :
    bounceG qb tb qs ta p0 k < 0 := by
  have := bounceG_strictAnti (qs := qs) htb hA hk
  rwa [bounceG_kStar htb hA hB] at this

lemma continuous_bounceP : Continuous (bounceP qb tb qs ta p0) := by
  unfold bounceP; fun_prop

/-- **Proposition 10.3 (unimodality), increasing branch.** -/
theorem bounceP_strictMonoOn (htb : 0 < tb) (hA : 0 < (ta + tb) * (qb - p0))
    (hB : 0 < ta * (qb - qs)) :
    StrictMonoOn (bounceP qb tb qs ta p0) (Iic (kStar qb tb qs ta p0)) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic _) continuous_bounceP.continuousOn
  intro k hk
  rw [interior_Iic] at hk
  rw [(hasDerivAt_bounceP qb tb qs ta p0 k).deriv]
  exact mul_pos (exp_pos _) (bounceG_pos htb hA hB hk)

/-- **Proposition 10.3 (unimodality), decreasing branch.** -/
theorem bounceP_strictAntiOn (htb : 0 < tb) (hA : 0 < (ta + tb) * (qb - p0))
    (hB : 0 < ta * (qb - qs)) :
    StrictAntiOn (bounceP qb tb qs ta p0) (Ici (kStar qb tb qs ta p0)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) continuous_bounceP.continuousOn
  intro k hk
  rw [interior_Ici] at hk
  rw [(hasDerivAt_bounceP qb tb qs ta p0 k).deriv]
  exact mul_neg_of_pos_of_neg (exp_pos _) (bounceG_neg htb hA hB hk)

/-- `k*` is the global maximiser. -/
theorem bounceP_le_kStar (htb : 0 < tb) (hA : 0 < (ta + tb) * (qb - p0))
    (hB : 0 < ta * (qb - qs)) (k : ℝ) :
    bounceP qb tb qs ta p0 k ≤ bounceP qb tb qs ta p0 (kStar qb tb qs ta p0) := by
  rcases le_total k (kStar qb tb qs ta p0) with h | h
  · exact (bounceP_strictMonoOn htb hA hB).monotoneOn h self_mem_Iic h
  · exact (bounceP_strictAntiOn htb hA hB).antitoneOn self_mem_Ici h h

/-- Closed form of the maximum. -/
theorem bounceP_kStar (htb : 0 < tb) (hA : 0 < (ta + tb) * (qb - p0))
    (hB : 0 < ta * (qb - qs)) :
    bounceP qb tb qs ta p0 (kStar qb tb qs ta p0)
      = qs + (qb - qs) * (tb / (ta + tb)) * exp (-(kStar qb tb qs ta p0 * ta)) := by
  have hab : ta + tb ≠ 0 := by
    rintro h; rw [h, zero_mul] at hA; exact lt_irrefl _ hA
  have hq : qb - p0 ≠ 0 := by
    rintro h; rw [h, mul_zero] at hA; exact lt_irrefl _ hA
  unfold bounceP
  rw [show -(kStar qb tb qs ta p0 * (ta + tb))
        = -(kStar qb tb qs ta p0 * ta) + -(kStar qb tb qs ta p0 * tb) by ring,
      exp_add, exp_kStar htb hA hB]
  field_simp; ring

end bounce

/-! ### One-compartment exact dwell: the quadratic root lies above the ceiling -/

/-- A monic quadratic negative at `M` has its larger root strictly above `M`. -/
theorem quad_root_gt {B C M : ℝ} (h : M ^ 2 - B * M + C < 0) :
    let r := (B + √(B ^ 2 - 4 * C)) / 2
    r ^ 2 - B * r + C = 0 ∧ M < r := by
  intro r
  have hD : 0 ≤ B ^ 2 - 4 * C := by nlinarith [sq_nonneg (B - 2 * M)]
  have hs := Real.sq_sqrt hD
  have hgt : 2 * M - B < √(B ^ 2 - 4 * C) := by
    rcases lt_or_ge (2 * M - B) 0 with h0 | h0
    · exact lt_of_lt_of_le h0 (Real.sqrt_nonneg _)
    · exact (Real.lt_sqrt h0).mpr (by nlinarith)
  constructor
  · simp only [r]; nlinarith [hs]
  · simp only [r]; linarith

/-- The exact-dwell quadratic evaluated at the ceiling `M`. -/
lemma dwell_quad_at_M (xinf M lam q : ℝ) (hlam : lam ≠ 0) :
    M ^ 2 - (xinf + M + M / lam) * M + (xinf * M + M / lam * q) = M / lam * (q - M) := by
  field_simp; ring

/-- **Exact dwell**: with `0 < M`, `0 < λ`, `q < M`, the dwell quadratic has a root above `M`. -/
theorem dwell_root_above (xinf M lam q : ℝ) (hM : 0 < M) (hlam : 0 < lam) (hq : q < M) :
    let B := xinf + M + M / lam
    let C := xinf * M + M / lam * q
    let r := (B + √(B ^ 2 - 4 * C)) / 2
    r ^ 2 - B * r + C = 0 ∧ M < r := by
  intro B C
  apply quad_root_gt
  simp only [B, C]
  rw [dwell_quad_at_M xinf M lam q hlam.ne']
  exact mul_neg_of_pos_of_neg (div_pos hM hlam) (by linarith)

/-! ### Counterexample numerics -/

lemma log_20_11_lt : log (20 / 11) < 0.59785 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

/-- `r₀ = 9/11 − log(20/11) > 0.2203` (hence `> 0.2183`). -/
theorem r0_gt : (0.2203 : ℝ) < 9 / 11 - log (20 / 11) := by
  have := log_20_11_lt; norm_num at this ⊢; linarith

theorem r0_gt' : (0.2183 : ℝ) < 9 / 11 - log (20 / 11) := by
  have := r0_gt; linarith

lemma exp_4_03802_gt : (56.7 : ℝ) < exp 4.03802 := by
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 14)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem exp_neg_4_03802_lt : exp (-4.03802) < 1 / 56.7 := by
  rw [exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) exp_4_03802_gt

/-- Risk bound used in the counterexample. -/
theorem risk_bound_lt :
    (0.01802 : ℝ) * 1801 / 2199 + 2 * exp (-4.03802) < 0.05004 := by
  have := exp_neg_4_03802_lt; norm_num at this ⊢; linarith

/-- The re-descent beats every monotone profile's risk floor: `R_rd < r₀`. -/
theorem risk_lt_r0 :
    (0.01802 : ℝ) * 1801 / 2199 + 2 * exp (-4.03802) < 9 / 11 - log (20 / 11) := by
  have := risk_bound_lt; have := r0_gt; linarith

/-- **Proposition (failure of monotonicity), `λ = 24`**: `J₂₄^rd < 24 r₀`. -/
theorem lambda24_gap :
    (4.03802 : ℝ) + 24 * ((0.01802 : ℝ) * 1801 / 2199 + 2 * exp (-4.03802))
      < 24 * (9 / 11 - log (20 / 11)) := by
  have := risk_bound_lt; have := r0_gt; linarith

end Marsh
