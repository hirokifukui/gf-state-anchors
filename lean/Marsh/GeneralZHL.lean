import Marsh.General

/-!
# Instances of the general planner

ZHL-16C at sea level in salt water, levels 1/3 m apart, stops every 3 m, breathing air or any
open-circuit nitrox plan whose inert fraction is at most that of air and never increases on the
way up (switches only to leaner gases shallower).
-/

open Real

namespace Marsh.Gen

open Marsh.P16 (kk aC bC kk_pos aC_nonneg bC_pos bC_le_one stopOf stopOf_nonneg stopOf_gt
  q_le_Pa_stop)

/-- Inspired inert pressure for a gas plan by depth: inert fraction `f z`, water vapour 0.0627. -/
noncomputable def gasQ (f : ℝ → ℝ) (z : ℝ) : ℝ := f z * (1 + z / 10 - 0.0627)

/-- A nitrox plan: inert fraction non-decreasing with depth, at most 0.79, non-negative. The
plan is extended below the surface by its surface value (depths are non-negative in the model). -/
structure NitroxPlan where
  f : ℝ → ℝ
  mono : Monotone f
  nonneg : ∀ z, 0 ≤ f z
  le_air : ∀ z, f z ≤ 0.79

/-- Inspired inert pressure of a nitrox plan, clamped at the surface. -/
noncomputable def NitroxPlan.q (g : NitroxPlan) (z : ℝ) : ℝ := gasQ g.f (max z 0)

lemma NitroxPlan.q_mono (g : NitroxPlan) : Monotone g.q := by
  intro x y hxy
  unfold NitroxPlan.q gasQ
  have hm : max x 0 ≤ max y 0 := max_le_max hxy le_rfl
  have h0 : 0 ≤ max x 0 := le_max_right _ _
  have h1 := g.mono hm; have h2 := g.nonneg (max x 0)
  nlinarith

lemma NitroxPlan.q_le_air (g : NitroxPlan) {z : ℝ} (hz : 0 ≤ z) : g.q z ≤ Marsh.P16.q z := by
  unfold NitroxPlan.q gasQ Marsh.P16.q Marsh.P16.Pa
  rw [max_eq_left hz]
  have := g.le_air z; have := g.nonneg z
  nlinarith

/-- ZHL-16C, sea level, salt water (0.1 bar per metre), levels 1/3 m apart, stops every 3 m. -/
noncomputable def zhl (g : NitroxPlan) : Params 16 where
  k := kk
  a := aC
  b := bC
  P0 := 1
  ρ := 1 / 10
  qi := g.q
  h := 1 / 3
  stop := stopOf
  k_pos := kk_pos
  a_nonneg := aC_nonneg
  b_pos := bC_pos
  b_le_one := bC_le_one
  P0_pos := one_pos
  ρ_nonneg := by norm_num
  h_pos := by norm_num
  qi_mono := g.q_mono
  stop_nonneg := stopOf_nonneg

/-- **Holding is safe for every nitrox plan and every non-negative GF schedule.** -/
theorem zhl_holdSafe (g : NitroxPlan) (gf : ℝ → ℝ) (hgf : ∀ s, 0 ≤ gf s) :
    HoldSafe (zhl g) gf := by
  intro j i
  have hz : (0 : ℝ) ≤ 1 / 3 * j := by positivity
  have e : (1 / 3 : ℝ) * j = (j : ℝ) / 3 := by ring
  have h1 : (zhl g).qi ((zhl g).h * j) ≤ Marsh.P16.q ((j : ℝ) / 3) := by
    show g.q (1 / 3 * j) ≤ _; rw [← e]; exact g.q_le_air hz
  have h2 := q_le_Pa_stop j
  have hP : Marsh.P16.Pa (stopOf j) = Pa (zhl g) (stopOf j) := by
    unfold Marsh.P16.Pa Pa zhl; simp only; ring
  have h3 : Pa (zhl g) (stopOf j) ≤ tol (zhl g) i (stopOf j) (gf (stopOf j)) := by
    unfold tol
    show Pa (zhl g) (stopOf j) ≤ Pa (zhl g) (stopOf j) + gf (stopOf j) *
      (aC i + Pa (zhl g) (stopOf j) / bC i - Pa (zhl g) (stopOf j))
    have hb := bC_pos i; have hb1 := bC_le_one i; have ha := aC_nonneg i
    have hPn := Pa_nonneg (zhl g) (stopOf_nonneg j)
    have hdiv : Pa (zhl g) (stopOf j) ≤ Pa (zhl g) (stopOf j) / bC i := by
      rw [le_div_iff₀ hb]; nlinarith
    nlinarith [mul_nonneg (hgf (stopOf j)) (by linarith :
      (0:ℝ) ≤ aC i + Pa (zhl g) (stopOf j) / bC i - Pa (zhl g) (stopOf j))]
  calc (zhl g).qi ((zhl g).h * j) ≤ Marsh.P16.q ((j : ℝ) / 3) := h1
    _ ≤ Marsh.P16.Pa (stopOf j) := h2
    _ = Pa (zhl g) (stopOf j) := hP
    _ ≤ tol (zhl g) i (stopOf j) (gf (stopOf j)) := h3

/-- Air as a nitrox plan. -/
noncomputable def air : NitroxPlan where
  f _ := 0.79
  mono _ _ _ := le_rfl
  nonneg _ := by norm_num
  le_air _ := le_rfl

end Marsh.Gen
