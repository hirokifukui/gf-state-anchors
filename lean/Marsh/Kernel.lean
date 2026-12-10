import Mathlib

/-!
# Marsh (arXiv:2510.17551v5): Lemma (exact downstream risk kernel) and r₀ as an integral

`Ψ_L(x) = ∫₀ᴸ (q + (x - q) e^{-kt} - M)₊ / M dt` with `q < M`, `k > 0`, `M > 0`.
-/

open Real Set intervalIntegral

namespace Marsh

section kernel
variable {k q M L x : ℝ}

/-- Normalised oversaturation along the shallow phase. -/
noncomputable def ovs (k q M x t : ℝ) : ℝ := (q + (x - q) * exp (-(k * t)) - M) / M

/-- Antiderivative of `ovs` in `t`. -/
noncomputable def ovsAnti (k q M x t : ℝ) : ℝ := ((q - M) * t - (x - q) * exp (-(k * t)) / k) / M

lemma hasDerivAt_ovsAnti (hk : k ≠ 0) (t : ℝ) :
    HasDerivAt (ovsAnti k q M x) (ovs k q M x t) t := by
  have h1 : HasDerivAt (fun t => exp (-(k * t))) (-k * exp (-(k * t))) t := by
    have := (((hasDerivAt_id t).const_mul k).neg).exp
    convert this using 1; simp; ring
  have h := ((((hasDerivAt_id t).const_mul (q - M)).sub
    ((h1.const_mul (x - q)).div_const k)).div_const M)
  unfold ovsAnti ovs
  convert h using 1
  field_simp; ring

lemma continuous_ovs : Continuous (ovs k q M x) := by unfold ovs; fun_prop

lemma integral_ovs (hk : k ≠ 0) (a b : ℝ) :
    ∫ t in a..b, ovs k q M x t = ovsAnti k q M x b - ovsAnti k q M x a :=
  integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_ovsAnti hk t)
    (continuous_ovs.intervalIntegrable _ _)

/-- Closed form, middle branch. -/
noncomputable def psiMid (k q M x : ℝ) : ℝ := (x - M - (M - q) * log ((x - q) / (M - q))) / (k * M)

/-- Closed form, full-exposure branch. -/
noncomputable def psiHi (k q M L x : ℝ) : ℝ := (q - M) * L / M + (x - q) * (1 - exp (-(k * L))) / (k * M)

/-- Hitting time of the ceiling. -/
noncomputable def hit (k q M x : ℝ) : ℝ := log ((x - q) / (M - q)) / k

/-- Upper threshold `U = q + (M - q) e^{kL}`. -/
noncomputable def Uthr (k q M L : ℝ) : ℝ := q + (M - q) * exp (k * L)

lemma exp_neg_hit (hk : 0 < k) (hqM : q < M) (hx : q < x) :
    exp (-(k * hit k q M x)) = (M - q) / (x - q) := by
  unfold hit
  rw [mul_div_cancel₀ _ hk.ne', exp_neg, exp_log (div_pos (by linarith) (by linarith)), inv_div]

lemma hit_nonneg (hk : 0 < k) (hqM : q < M) (hMx : M ≤ x) : 0 ≤ hit k q M x := by
  unfold hit
  apply div_nonneg _ hk.le
  apply log_nonneg
  rw [le_div_iff₀ (by linarith)]; linarith

lemma hit_lt (hk : 0 < k) (hqM : q < M) (hMx : M < x) (hxU : x < Uthr k q M L) :
    hit k q M x < L := by
  unfold hit Uthr at *
  rw [div_lt_iff₀ hk]
  have h1 : 0 < (x - q) / (M - q) := div_pos (by linarith) (by linarith)
  rw [mul_comm, ← exp_lt_exp, exp_log h1, div_lt_iff₀ (by linarith)]
  linarith

/-- **Kernel, middle branch**: `Ψ_L(x)` equals the closed form for `M < x < U`. -/
theorem psi_mid_eq (hk : 0 < k) (hM : 0 < M) (hqM : q < M) (hMx : M < x)
    (hxU : x < Uthr k q M L) :
    ∫ t in (0:ℝ)..L, max (ovs k q M x t) 0 = psiMid k q M x := by
  set h := hit k q M x
  have h0 := hit_nonneg hk hqM hMx.le
  have hL := hit_lt hk hqM hMx hxU
  have hint : ∀ a b, IntervalIntegrable (fun t => max (ovs k q M x t) 0) MeasureTheory.volume a b :=
    fun a b => (continuous_ovs.max continuous_const).intervalIntegrable a b
  rw [← integral_add_adjacent_intervals (hint 0 h) (hint h L)]
  have e1 : ∫ t in (0:ℝ)..h, max (ovs k q M x t) 0 = ∫ t in (0:ℝ)..h, ovs k q M x t := by
    apply integral_congr
    intro t ht
    rw [uIcc_of_le h0] at ht
    apply max_eq_left
    unfold ovs
    apply div_nonneg _ hM.le
    have : exp (-(k * h)) ≤ exp (-(k * t)) := exp_le_exp.mpr (by nlinarith [ht.2])
    rw [exp_neg_hit hk hqM (by linarith)] at this
    have hxq : 0 < x - q := by linarith
    have := mul_le_mul_of_nonneg_left this hxq.le
    rw [mul_div_cancel₀ _ hxq.ne'] at this
    linarith
  have e2 : ∫ t in h..L, max (ovs k q M x t) 0 = ∫ t in h..L, (0:ℝ) := by
    apply integral_congr
    intro t ht
    rw [uIcc_of_le hL.le] at ht
    apply max_eq_right
    unfold ovs
    apply div_nonpos_of_nonpos_of_nonneg _ hM.le
    have : exp (-(k * t)) ≤ exp (-(k * h)) := exp_le_exp.mpr (by nlinarith [ht.1])
    rw [exp_neg_hit hk hqM (by linarith)] at this
    have hxq : 0 < x - q := by linarith
    have := mul_le_mul_of_nonneg_left this hxq.le
    rw [mul_div_cancel₀ _ hxq.ne'] at this
    linarith
  rw [e1, e2, integral_zero, add_zero, integral_ovs hk.ne']
  unfold ovsAnti psiMid
  rw [exp_neg_hit hk hqM (by linarith)]
  simp only [mul_zero, neg_zero, exp_zero, mul_one]
  have hxq : x - q ≠ 0 := by linarith
  unfold h hit
  field_simp
  ring

/-- **Kernel, lower branch**: no exposure when `x ≤ M`. -/
theorem psi_low_eq (hk : 0 < k) (hM : 0 < M) (hqM : q < M) (hxM : x ≤ M) (hL : 0 ≤ L) :
    ∫ t in (0:ℝ)..L, max (ovs k q M x t) 0 = 0 := by
  suffices h : ∫ t in (0:ℝ)..L, max (ovs k q M x t) 0 = ∫ t in (0:ℝ)..L, (0:ℝ) by
    rw [h, integral_zero]
  apply integral_congr
  intro t ht
  rw [uIcc_of_le hL] at ht
  apply max_eq_right
  unfold ovs
  apply div_nonpos_of_nonpos_of_nonneg _ hM.le
  have h1 : exp (-(k * t)) ≤ 1 := by rw [exp_le_one_iff]; nlinarith [ht.1]
  rcases le_total x q with hxq | hxq
  · nlinarith [exp_pos (-(k * t))]
  · nlinarith

/-- **Kernel, upper branch**: full exposure for `x ≥ U`. -/
theorem psi_hi_eq (hk : 0 < k) (hM : 0 < M) (hqM : q < M) (hL : 0 ≤ L)
    (hxU : Uthr k q M L ≤ x) :
    ∫ t in (0:ℝ)..L, max (ovs k q M x t) 0 = psiHi k q M L x := by
  have e : ∫ t in (0:ℝ)..L, max (ovs k q M x t) 0 = ∫ t in (0:ℝ)..L, ovs k q M x t := by
    apply integral_congr
    intro t ht
    rw [uIcc_of_le hL] at ht
    apply max_eq_left
    unfold ovs
    apply div_nonneg _ hM.le
    unfold Uthr at hxU
    have h1 : exp (-(k * L)) ≤ exp (-(k * t)) := exp_le_exp.mpr (by nlinarith [ht.2])
    have h2 : (M - q) ≤ (x - q) * exp (-(k * L)) := by
      have := mul_le_mul_of_nonneg_right (by linarith : (M - q) * exp (k * L) ≤ x - q)
        (exp_pos (-(k * L))).le
      rwa [mul_assoc, ← exp_add, show k * L + -(k * L) = 0 by ring, exp_zero, mul_one] at this
    have hxq : 0 ≤ x - q := by nlinarith [exp_pos (k * L)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hxq]
  rw [e, integral_ovs hk.ne']
  unfold ovsAnti psiHi
  simp only [mul_zero, neg_zero, exp_zero, mul_one]
  field_simp
  ring

/-- The branches agree at `M` and at `U` (continuity). -/
theorem psiMid_at_M (hqM : q < M) : psiMid k q M M = 0 := by
  unfold psiMid
  rw [div_self (by linarith : M - q ≠ 0), log_one]; simp

theorem psiMid_at_U (hk : 0 < k) (hM : 0 < M) (hqM : q < M) :
    psiMid k q M (Uthr k q M L) = psiHi k q M L (Uthr k q M L) := by
  unfold psiMid psiHi Uthr
  have hMq : M - q ≠ 0 := by linarith
  rw [show q + (M - q) * exp (k * L) - q = (M - q) * exp (k * L) by ring,
    mul_div_cancel_left₀ _ hMq, log_exp, exp_neg]
  have := exp_pos (k * L)
  field_simp
  ring

/-- Derivative on the middle branch. -/
theorem hasDerivAt_psiMid (hk : 0 < k) (hM : 0 < M) (hqM : q < M) (hx : q < x) :
    HasDerivAt (psiMid k q M) ((x - M) / (k * M * (x - q))) x := by
  have hMq : 0 < M - q := by linarith
  have hxq : 0 < x - q := by linarith
  have hl : HasDerivAt (fun y => log ((y - q) / (M - q))) (1 / (x - q)) x := by
    have h1 : HasDerivAt (fun y => (y - q) / (M - q)) (1 / (M - q)) x :=
      ((hasDerivAt_id x).sub_const q).div_const (M - q)
    have := h1.log (div_pos hxq hMq).ne'
    convert this using 1; field_simp
  have h := (((hasDerivAt_id x).sub_const M).sub (hl.const_mul (M - q))).div_const (k * M)
  unfold psiMid
  convert h using 1
  field_simp; ring

/-- Derivatives agree at the branch points: `0` at `M`, `(1 - e^{-kL})/(kM)` at `U`. -/
theorem psiMid_deriv_at_M : (M - M) / (k * M * (M - q)) = 0 := by simp

theorem psiMid_deriv_at_U (hk : 0 < k) (hM : 0 < M) (hqM : q < M) :
    (Uthr k q M L - M) / (k * M * (Uthr k q M L - q)) = (1 - exp (-(k * L))) / (k * M) := by
  unfold Uthr
  have hMq : M - q ≠ 0 := by linarith
  have := exp_pos (k * L)
  rw [exp_neg]
  field_simp
  ring

/-- Strict convexity on the middle branch: the derivative has positive derivative. -/
theorem psiMid_second (hk : 0 < k) (hM : 0 < M) (hqM : q < M) (hx : q < x) :
    HasDerivAt (fun y => (y - M) / (k * M * (y - q))) ((M - q) / (k * M * (x - q) ^ 2)) x ∧
      0 < (M - q) / (k * M * (x - q) ^ 2) := by
  have hxq : 0 < x - q := by linarith
  refine ⟨?_, by positivity⟩
  have hden : HasDerivAt (fun y => k * M * (y - q)) (k * M) x := by
    simpa using ((hasDerivAt_id x).sub_const q).const_mul (k * M)
  have h := ((hasDerivAt_id' x).sub_const M).div hden (by positivity)
  convert h using 1
  field_simp; ring

end kernel

/-! ### r₀ as the integral of the monotone-profile oversaturation -/

/-- `∫₀^{log(20/11)} (2e^{-t}/(11/10) - 1) dt = 9/11 - log(20/11)`. -/
theorem r0_integral :
    ∫ t in (0:ℝ)..log (20 / 11), (2 * exp (-t) / (11 / 10) - 1) = 9 / 11 - log (20 / 11) := by
  have hd : ∀ t, HasDerivAt (fun t => -(20 / 11) * exp (-t) - t) (2 * exp (-t) / (11 / 10) - 1) t := by
    intro t
    have := ((((hasDerivAt_id t).neg).exp).const_mul (-(20 / 11 : ℝ))).sub (hasDerivAt_id t)
    convert this using 1
    simp; ring
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (by
    apply Continuous.intervalIntegrable; fun_prop)]
  rw [exp_neg, exp_log (by norm_num)]
  simp; ring

end Marsh
