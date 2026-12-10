import Marsh.FiniteZHL

/-!
# A realistic staged planner with a finite ascent rate

Levels `j` at depth `j/3` m; one step `dt` either holds or ascends 1/3 m (so 10 m/min for
`dt = 2 s`). Stops are every 3 m: the state at level `j` must meet the ceiling of the stop
`S j = 3 ⌊j/9⌋` at or above it (the next stop on the way up), with a GF schedule depending only on
that stop depth and fixed in advance. Holding and ascending are decided every step, as dive
computers do (OSTC4 every 10 s, hwOS every 2 s); whole-minute stop times are only a display.
-/

open Real

namespace Marsh.P16

/-- Depth of the stop at or above level `j` (levels are 1/3 m apart). -/
def stopOf (j : ℕ) : ℝ := 3 * (j / 9 : ℕ)

lemma stopOf_nonneg (j : ℕ) : 0 ≤ stopOf j := by unfold stopOf; positivity

lemma stopOf_le (j : ℕ) : stopOf j ≤ (j : ℝ) / 3 := by
  unfold stopOf
  have : ((j / 9 : ℕ) : ℝ) * 9 ≤ j := by exact_mod_cast Nat.div_mul_le_self j 9
  linarith

lemma stopOf_gt (j : ℕ) : (j : ℝ) / 3 - 3 < stopOf j := by
  unfold stopOf
  have h : j < (j / 9 + 1) * 9 := by omega
  have : (j : ℝ) < ((j / 9 : ℕ) + 1) * 9 := by exact_mod_cast h
  linarith

/-- The inspired pressure at any depth is below the ambient pressure of the stop above it. -/
lemma q_le_Pa_stop (j : ℕ) : q ((j : ℝ) / 3) ≤ Pa (stopOf j) := by
  have h1 := stopOf_gt j; have h0 := stopOf_nonneg j
  unfold q Pa
  rcases le_or_gt ((j : ℝ) / 3) 1.93 with h | h
  · nlinarith
  · nlinarith

lemma Pa_le_tol (i : Fin 16) {z g : ℝ} (hz : 0 ≤ z) (hg : 0 ≤ g) : Pa z ≤ tol i z g := by
  unfold tol
  have hb := bC_pos i; have hb1 := bC_le_one i; have ha := aC_nonneg i
  have hP : 0 < Pa z := by unfold Pa; positivity
  have : Pa z ≤ Pa z / bC i := by rw [le_div_iff₀ hb]; nlinarith
  nlinarith [mul_nonneg hg (by linarith : 0 ≤ aC i + Pa z / bC i - Pa z)]

/-- The staged planner model: GF `gf s ≥ 0` at stop depth `s`, fixed in advance. -/
noncomputable def fineModel (dt : ℝ) (hdt : 0 < dt) (gf : ℝ → ℝ) (hgf : ∀ s, 0 ≤ gf s) :
    Finite.Model (Fin 16 → ℝ) where
  Φ j x i := flow (kk i) (q ((j : ℝ) / 3)) dt (x i)
  Ψ j x i := ramp (kk i) (q ((j : ℝ) / 3)) (q ((j : ℝ) / 3 - 1 / 3)) dt (x i)
  F j x := ∀ i, x i ≤ tol i (stopOf j) (gf (stopOf j))
  Φ_mono j x y h i := flow_mono_x' (h i)
  Ψ_mono j x y h i := ramp_mono (h i)
  Ψ_le_Φ j x i := ramp_le_flow (kk_pos i) hdt (q_mono (by linarith))
  Φ_level j j' x h i := flow_mono_q' (kk_pos i).le hdt.le (q_mono (by
    have : (j : ℝ) ≤ j' := by exact_mod_cast h
    linarith))
  Φ_le_Ψ j j' x h i := by
    have hjj : (j : ℝ) / 3 ≤ (j' : ℝ) / 3 - 1 / 3 := by
      have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h
      linarith
    exact (flow_mono_q' (kk_pos i).le hdt.le (q_mono hjj)).trans
      (flow_le_ramp (kk_pos i) hdt (q_mono (by linarith)))
  F_down j x y h hy i := (h i).trans (hy i)
  F_stay j x hx i := flow_le_of (kk_pos i).le hdt.le (hx i)
    ((q_le_Pa_stop j).trans (Pa_le_tol i (stopOf_nonneg j) (hgf _)))

/-- **Staged planner, finite rate: dominance over every schedule of holds and ascents.** -/
theorem fine_dominates (dt : ℝ) (hdt : 0 < dt) (gf : ℝ → ℝ) (hgf : ∀ s, 0 ≤ gf s)
    (p0 : ℕ × (Fin 16 → ℝ)) (h0 : (fineModel dt hdt gf hgf).F p0.1 p0.2)
    (σ : Finite.Sched (fineModel dt hdt gf hgf)) (hj : p0.1 ≤ σ.j 0) (hx : p0.2 ≤ σ.y 0) (t : ℕ) :
    (Finite.traj (fineModel dt hdt gf hgf) p0 t).1 ≤ σ.j t :=
  (Finite.dominates _ p0 h0 σ hj hx t).1

/-- **Longer or deeper bottom phases never surface earlier.** -/
theorem fine_mono_start (dt : ℝ) (hdt : 0 < dt) (gf : ℝ → ℝ) (hgf : ∀ s, 0 ≤ gf s)
    {p0 p1 : ℕ × (Fin 16 → ℝ)} (h0 : (fineModel dt hdt gf hgf).F p0.1 p0.2)
    (h1 : (fineModel dt hdt gf hgf).F p1.1 p1.2) (hj : p0.1 ≤ p1.1) (hx : p0.2 ≤ p1.2) (t : ℕ) :
    (Finite.traj (fineModel dt hdt gf hgf) p0 t).1 ≤ (Finite.traj (fineModel dt hdt gf hgf) p1 t).1 :=
  Finite.mono_start _ h0 h1 hj hx t

/-- **A lower GF schedule never surfaces earlier.** -/
theorem fine_conservative (dt : ℝ) (hdt : 0 < dt) (gf gf' : ℝ → ℝ) (hgf : ∀ s, 0 ≤ gf s)
    (hle : ∀ s, gf s ≤ gf' s) (p0 : ℕ × (Fin 16 → ℝ)) (h0 : (fineModel dt hdt gf hgf).F p0.1 p0.2)
    (t : ℕ) :
    (Finite.traj (fineModel dt hdt gf' (fun s => (hgf s).trans (hle s))) p0 t).1
      ≤ (Finite.traj (fineModel dt hdt gf hgf) p0 t).1 := by
  refine Finite.looser (fineModel dt hdt gf hgf)
    (fineModel dt hdt gf' (fun s => (hgf s).trans (hle s))) rfl rfl
    (fun j x h i => (h i).trans ?_) p0 h0 t
  unfold tol
  have hb := bC_pos i; have hb1 := bC_le_one i; have ha := aC_nonneg i
  have hP : 0 < Pa (stopOf j) := by unfold Pa; have := stopOf_nonneg j; positivity
  have : Pa (stopOf j) ≤ Pa (stopOf j) / bC i := by rw [le_div_iff₀ hb]; nlinarith
  nlinarith [hle (stopOf j)]

/-- **Time consistency.** -/
theorem fine_consistent (dt : ℝ) (hdt : 0 < dt) (gf : ℝ → ℝ) (hgf : ∀ s, 0 ≤ gf s)
    (p0 : ℕ × (Fin 16 → ℝ)) (s t : ℕ) :
    Finite.traj (fineModel dt hdt gf hgf) p0 (s + t)
      = Finite.traj (fineModel dt hdt gf hgf) (Finite.traj (fineModel dt hdt gf hgf) p0 s) t :=
  Finite.traj_shift _ p0 s t

end Marsh.P16
