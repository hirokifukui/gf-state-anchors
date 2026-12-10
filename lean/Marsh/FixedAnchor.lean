import Marsh.Wrapper

/-!
# A GF line with an anchor fixed in advance

`gfLine lo hi A0 z = lo` at and below the anchor `A0`, linear from `lo` to `hi` above it.
Under a simple condition on `A0`, every ZHL-16C tolerance increases with depth, so the
stop-by-stop planner is the greedy planner of `Greedy.lean`, and all monotonicity and
time-consistency theorems apply.
-/

open Real

namespace Marsh.P16

/-- GF line with a fixed anchor `A0 > 0`. -/
noncomputable def gfLine (lo hi A0 z : ℝ) : ℝ := if A0 ≤ z then lo else hi + (lo - hi) * (z / A0)

/-- Tolerance written with `c = 1/b - 1`. -/
lemma tol_eq (i : Fin 16) (z g : ℝ) :
    tol i z g = Pa z + g * (aC i + Pa z * (1 / bC i - 1)) := by
  unfold tol; have := (bC_pos i).ne'; field_simp; ring

/-- **Depth monotonicity of the fixed-anchor tolerance.** With `0 ≤ lo ≤ hi`, `c = 1/b - 1 ≥ 0` and
`(hi - lo)(a + c) ≤ A0/10 · (1 + c(2 lo - hi))`, the tolerance is non-decreasing in depth. -/
theorem tol_gfLine_mono (i : Fin 16) {lo hi A0 z z' : ℝ} (hA : 0 < A0) (hlo : 0 ≤ lo)
    (hlh : lo ≤ hi) (hz : 0 ≤ z) (hzz : z ≤ z')
    (hcond : (hi - lo) * (aC i + (1 / bC i - 1)) ≤ A0 / 10 * (1 + (1 / bC i - 1) * (2 * lo - hi))) :
    tol i z (gfLine lo hi A0 z) ≤ tol i z' (gfLine lo hi A0 z') := by
  have hc : 0 ≤ 1 / bC i - 1 := by
    have := bC_pos i; have := bC_le_one i
    rw [sub_nonneg, le_div_iff₀ (bC_pos i)]; linarith
  have ha := aC_nonneg i
  set c := 1 / bC i - 1
  set a := aC i
  rw [tol_eq, tol_eq]
  unfold gfLine Pa
  -- region above the anchor: quadratic in depth with nonnegative difference quotient
  have upper : ∀ u u', 0 ≤ u → u ≤ u' → u' ≤ A0 →
      (1 + u / 10) + (hi + (lo - hi) * (u / A0)) * (a + (1 + u / 10) * c)
        ≤ (1 + u' / 10) + (hi + (lo - hi) * (u' / A0)) * (a + (1 + u' / 10) * c) := by
    intro u u' hu huu hu'
    have key : 0 ≤ 1 / 10 + hi * c / 10 - (hi - lo) / A0 * (a + c) - (hi - lo) / A0 * c * (u + u') / 10 := by
      have h1 : (hi - lo) / A0 * (a + c) ≤ (1 + c * (2 * lo - hi)) / 10 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hA]; nlinarith
      have h2 : (hi - lo) / A0 * c * (u + u') / 10 ≤ (hi - lo) * c * 2 / 10 := by
        have hs : 0 ≤ (hi - lo) / A0 * c := by positivity
        have : (hi - lo) / A0 * (u + u') ≤ (hi - lo) * 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hA]; nlinarith
        nlinarith
      nlinarith
    have expand : ((1 + u' / 10) + (hi + (lo - hi) * (u' / A0)) * (a + (1 + u' / 10) * c))
        - ((1 + u / 10) + (hi + (lo - hi) * (u / A0)) * (a + (1 + u / 10) * c))
        = (u' - u) * (1 / 10 + hi * c / 10 - (hi - lo) / A0 * (a + c)
            - (hi - lo) / A0 * c * (u + u') / 10) := by
      field_simp; ring
    nlinarith [mul_nonneg (sub_nonneg.mpr huu) key]
  -- region below the anchor: GF is lo, tolerance increasing
  have lower : ∀ u u', u ≤ u' →
      (1 + u / 10) + lo * (a + (1 + u / 10) * c) ≤ (1 + u' / 10) + lo * (a + (1 + u' / 10) * c) := by
    intro u u' h; nlinarith [mul_nonneg hlo hc]
  -- value at the anchor agrees from both sides
  have atA : (1 + A0 / 10) + (hi + (lo - hi) * (A0 / A0)) * (a + (1 + A0 / 10) * c)
      = (1 + A0 / 10) + lo * (a + (1 + A0 / 10) * c) := by
    rw [div_self hA.ne']; ring
  by_cases h1 : A0 ≤ z
  · have h2 : A0 ≤ z' := h1.trans hzz
    simp only [if_pos h1, if_pos h2]; exact lower _ _ hzz
  · push Not at h1
    by_cases h2 : A0 ≤ z'
    · simp only [if_neg (not_le.mpr h1), if_pos h2]
      exact (upper z A0 hz h1.le le_rfl).trans (atA.le.trans (lower _ _ h2))
    · push Not at h2
      simp only [if_neg (not_le.mpr h1), if_neg (not_le.mpr h2)]
      exact upper z z' hz hzz h2.le

/-- ZHL-16C on the 3 m grid with a fixed-anchor GF line. -/
noncomputable def lineModel (lo hi A0 : ℝ) : Greedy.Model (Fin 16 → ℝ) :=
  fixedModel (fun j => gfLine lo hi A0 (3 * j))

/-- Under the anchor condition for every compartment, ceilings deepen with depth (so the
stop-by-stop planner reaches exactly the greedy level). -/
theorem lineModel_up {lo hi A0 : ℝ} (hA : 0 < A0) (hlo : 0 ≤ lo) (hlh : lo ≤ hi)
    (hcond : ∀ i : Fin 16,
      (hi - lo) * (aC i + (1 / bC i - 1)) ≤ A0 / 10 * (1 + (1 / bC i - 1) * (2 * lo - hi))) :
    ∀ j j' x, j ≤ j' → (lineModel lo hi A0).F j x → (lineModel lo hi A0).F j' x := by
  intro j j' x hj hx i
  have hjj : (3 * (j : ℝ)) ≤ 3 * j' := by have : (j : ℝ) ≤ j' := by exact_mod_cast hj
                                          linarith
  exact (hx i).trans (tol_gfLine_mono i hA hlo hlh (by positivity) hjj (hcond i))

lemma gfLine_nonneg {lo hi A0 z : ℝ} (hA : 0 < A0) (hlo : 0 ≤ lo) (hlh : lo ≤ hi) (hz : 0 ≤ z) :
    0 ≤ gfLine lo hi A0 z := by
  unfold gfLine
  split_ifs with h
  · exact hlo
  · push Not at h
    have : z / A0 ≤ 1 := (div_le_one hA).mpr h.le
    have : 0 ≤ z / A0 := div_nonneg hz hA.le
    nlinarith

/-- Holding at a feasible stop keeps it feasible (the planner never descends). -/
theorem lineModel_stay {lo hi A0 : ℝ} (hA : 0 < A0) (hlo : 0 ≤ lo) (hlh : lo ≤ hi) :
    ∀ j x, (lineModel lo hi A0).F j x → (lineModel lo hi A0).F j ((lineModel lo hi A0).Φ j x) := by
  intro j x hx i
  exact flow_le_of (kk_pos i).le zero_le_one (hx i)
    (q_le_tol i (by positivity) (gfLine_nonneg hA hlo hlh (by positivity)))

/-- The anchor condition holds for GF 30/70 with the anchor at 21 m (all 16 compartments). -/
theorem cond_30_70_21 : ∀ i : Fin 16,
    ((0.7:ℝ) - 0.3) * (aC i + (1 / bC i - 1)) ≤ 21 / 10 * (1 + (1 / bC i - 1) * (2 * 0.3 - 0.7)) := by
  intro i; fin_cases i <;> norm_num [aC, bC]

end Marsh.P16
