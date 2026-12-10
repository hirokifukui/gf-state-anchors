import Marsh.P16
import Marsh.Greedy

/-!
# The dichotomy on the ZHL-16C model

With a constant gradient factor (depth-only ceilings, Marsh's setting) the 16-compartment model
on the 3 m grid is a history-free model, so the greedy planner is time-optimal: no voluntary
deep stop and no shorter bottom exposure can surface earlier. Under the first-stop anchor rule
this fails (`anchor_paradox_16`).
-/

open Real

namespace Marsh.P16

lemma flow_mono_q' {k t q q' x : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) (hq : q ≤ q') :
    flow k q t x ≤ flow k q' t x := by
  unfold flow
  have h1 : exp (-(k * t)) ≤ 1 := by rw [exp_le_one_iff]; nlinarith
  nlinarith

lemma flow_mono_x' {k t q x y : ℝ} (hxy : x ≤ y) : flow k q t x ≤ flow k q t y := by
  unfold flow; nlinarith [exp_pos (-(k * t))]

lemma q_mono {z z' : ℝ} (h : z ≤ z') : q z ≤ q z' := by unfold q Pa; linarith

lemma tol_mono (i : Fin 16) {g z z' : ℝ} (hg : 0 ≤ g) (h : z ≤ z') : tol i z g ≤ tol i z' g := by
  unfold tol Pa
  have hb := bC_pos i; have hb1 := bC_le_one i
  have h1 : (1 + z / 10) / bC i ≤ (1 + z' / 10) / bC i :=
    div_le_div_of_nonneg_right (by linarith) hb.le
  have h2 : (1 + z' / 10) - (1 + z / 10) ≤ (1 + z' / 10) / bC i - (1 + z / 10) / bC i := by
    rw [← sub_div, le_div_iff₀ hb]; nlinarith
  nlinarith

/-- ZHL-16C on the 3 m grid with a constant gradient factor `g ≥ 0`, one-minute steps. -/
noncomputable def constModel (g : ℝ) (_hg : 0 ≤ g) : Greedy.Model (Fin 16 → ℝ) where
  Φ j x i := flow (kk i) (q (3 * j)) 1 (x i)
  F j x := ∀ i, x i ≤ tol i (3 * j) g
  Φ_mono j x y hxy i := flow_mono_x' (hxy i)
  Φ_level j j' x hj i := flow_mono_q' (kk_pos i).le zero_le_one (q_mono (by
    have : (j : ℝ) ≤ j' := by exact_mod_cast hj
    linarith))
  F_down j x y hxy hy i := (hxy i).trans (hy i)

/-- ZHL-16C with any GF schedule fixed in advance (`gf j` at level `j`, e.g. a GF line with an
anchor that does not depend on the dive). The tolerance need not be monotone in depth. -/
noncomputable def fixedModel (gf : ℕ → ℝ) : Greedy.Model (Fin 16 → ℝ) where
  Φ j x i := flow (kk i) (q (3 * j)) 1 (x i)
  F j x := ∀ i, x i ≤ tol i (3 * j) (gf j)
  Φ_mono j x y hxy i := flow_mono_x' (hxy i)
  Φ_level j j' x hj i := flow_mono_q' (kk_pos i).le zero_le_one (q_mono (by
    have : (j : ℝ) ≤ j' := by exact_mod_cast hj
    linarith))
  F_down j x y hxy hy i := (hxy i).trans (hy i)

/-- **Fixed GF schedule: no bottom-time paradox.** A longer bottom phase never lets the greedy
planner surface earlier. -/
theorem fixed_gf_bottom_mono (gf : ℕ → ℝ) {x0 x1 : Fin 16 → ℝ} (h : x0 ≤ x1)
    (hx : ∀ t, ∃ j, (fixedModel gf).F j (Greedy.gtraj (fixedModel gf) x1 t)) (t : ℕ) :
    Greedy.glev (fixedModel gf) (Greedy.gtraj (fixedModel gf) x0 t)
      ≤ Greedy.glev (fixedModel gf) (Greedy.gtraj (fixedModel gf) x1 t) :=
  (Greedy.greedy_mono_init _ h hx t).2

/-- **Constant GF: no voluntary stop helps.** -/
theorem const_gf_greedy_optimal (g : ℝ) (hg : 0 ≤ g) (x0 : Fin 16 → ℝ)
    (σ : Greedy.Sched (constModel g hg)) (h0 : x0 ≤ σ.y 0) (t : ℕ) (ht : σ.j t = 0) :
    Greedy.glev (constModel g hg) (Greedy.gtraj (constModel g hg) x0 t) = 0 :=
  Greedy.greedy_surfaces_first _ x0 σ h0 t ht

/-- A longer bottom phase gives a higher state (on-gassing from surface saturation). -/
lemma bottom_mono (i : Fin 16) {t t' : ℝ} (htt : t ≤ t') :
    flow (kk i) (q 21) t (q 0) ≤ flow (kk i) (q 21) t' (q 0) := by
  unfold flow
  have : exp (-(kk i * t')) ≤ exp (-(kk i * t)) :=
    exp_le_exp.mpr (by nlinarith [(kk_pos i).le])
  have hq : q 0 - q 21 ≤ 0 := by unfold q Pa; norm_num
  nlinarith

/-- **Fixed anchor: lowering GF_low or GF_high never shortens the plan.** If the GF schedule `gf`
is pointwise below `gf'` (e.g. the same fixed anchor with lower `GF_low`), the greedy plan under
`gf'` is never behind the one under `gf`. -/
theorem fixed_gf_conservative (gf gf' : ℕ → ℝ) (hle : ∀ j, gf j ≤ gf' j) (x0 : Fin 16 → ℝ)
    (hx : ∀ t, ∃ j, (fixedModel gf).F j (Greedy.gtraj (fixedModel gf) x0 t)) (t : ℕ) :
    Greedy.glev (fixedModel gf') (Greedy.gtraj (fixedModel gf') x0 t)
      ≤ Greedy.glev (fixedModel gf) (Greedy.gtraj (fixedModel gf) x0 t) := by
  refine (Greedy.greedy_looser (fixedModel gf) (fixedModel gf') rfl (fun j x h i => ?_) x0 hx t).2
  refine (h i).trans ?_
  unfold tol
  have hb := bC_pos i; have hb1 := bC_le_one i; have ha := aC_nonneg i
  have hP : 0 < Pa (3 * j) := by unfold Pa; positivity
  have : Pa (3 * j) ≤ Pa (3 * j) / bC i := by rw [le_div_iff₀ hb]; nlinarith
  nlinarith [hle j]

end Marsh.P16
