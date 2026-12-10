import Marsh.FixedAnchor

/-!
# Finite ascent rate

Uniform time step `dt`: in one step the planner either holds at its level (`Φ j`) or ascends
one grid level (`Ψ j`, linear ramp, Schreiner exposure). The planner ascends whenever the state
after the ramp meets the next level's ceiling, otherwise holds. Any other schedule of holds and
one-level ascents (no descents, Marsh's operational constraint) that starts no shallower from a
state no lower stays at least as deep, with a state at least as high, at every step.
-/

namespace Marsh.Finite

variable {S : Type*} [Preorder S]

structure Model (S : Type*) [Preorder S] where
  Φ : ℕ → S → S
  Ψ : ℕ → S → S
  F : ℕ → S → Prop
  Φ_mono : ∀ j, Monotone (Φ j)
  Ψ_mono : ∀ j, Monotone (Ψ j)
  Ψ_le_Φ : ∀ j x, Ψ j x ≤ Φ j x
  Φ_level : ∀ j j' x, j ≤ j' → Φ j x ≤ Φ j' x
  Φ_le_Ψ : ∀ j j' x, j < j' → Φ j x ≤ Ψ j' x
  F_down : ∀ j x y, x ≤ y → F j y → F j x
  F_stay : ∀ j x, F j x → F j (Φ j x)

variable (M : Model S)

open Classical in
/-- One planner step from level `j`. -/
noncomputable def step (p : ℕ × S) : ℕ × S :=
  if 0 < p.1 ∧ M.F (p.1 - 1) (M.Ψ p.1 p.2) then (p.1 - 1, M.Ψ p.1 p.2) else (p.1, M.Φ p.1 p.2)

noncomputable def traj (p0 : ℕ × S) : ℕ → ℕ × S
  | 0 => p0
  | t + 1 => step M (traj p0 t)

/-- A feasible schedule of holds and one-level ascents. -/
structure Sched (M : Model S) where
  j : ℕ → ℕ
  y : ℕ → S
  move : ∀ t, (j (t + 1) = j t ∧ y (t + 1) = M.Φ (j t) (y t)) ∨
              (0 < j t ∧ j (t + 1) = j t - 1 ∧ y (t + 1) = M.Ψ (j t) (y t))
  feas : ∀ t, M.F (j t) (y t)

lemma step_feas {p : ℕ × S} (h : M.F p.1 p.2) : M.F (step M p).1 (step M p).2 := by
  unfold step; split_ifs with hc
  · exact hc.2
  · exact M.F_stay _ _ h

/-- **Dominance with a finite ascent rate.** -/
theorem dominates (p0 : ℕ × S) (h0 : M.F p0.1 p0.2) (σ : Sched M) (hj0 : p0.1 ≤ σ.j 0)
    (hx0 : p0.2 ≤ σ.y 0) : ∀ t, (traj M p0 t).1 ≤ σ.j t ∧ (traj M p0 t).2 ≤ σ.y t ∧
      M.F (traj M p0 t).1 (traj M p0 t).2 := by
  intro t
  induction t with
  | zero => exact ⟨hj0, hx0, h0⟩
  | succ t ih =>
    obtain ⟨hj, hx, hf⟩ := ih
    rw [show traj M p0 (t + 1) = step M (traj M p0 t) from rfl]
    set g := (traj M p0 t).1; set x := (traj M p0 t).2
    refine ⟨?_, ?_, step_feas M hf⟩
    · -- levels
      rcases σ.move t with ⟨hjm, hym⟩ | ⟨hpos, hjm, hym⟩
      · -- σ holds
        unfold step; split_ifs <;> simp only <;> omega
      · -- σ ascends from j' = σ.j t
        rcases lt_or_eq_of_le hj with hlt | heq
        · unfold step; split_ifs <;> simp only <;> omega
        · -- same level: greedy's ramp state is below σ's, so it may ascend as well
          have hfeas : M.F (g - 1) (M.Ψ g x) := by
            have := σ.feas (t + 1); rw [hjm, hym, ← heq] at this
            exact M.F_down _ _ _ (M.Ψ_mono _ hx) this
          have hg : 0 < g := heq ▸ hpos
          unfold step; rw [if_pos ⟨hg, hfeas⟩]; simp only; omega
    · -- states
      rcases σ.move t with ⟨hjm, hym⟩ | ⟨hpos, hjm, hym⟩
      · rw [hym]; unfold step; split_ifs
        · exact (M.Ψ_le_Φ _ _).trans ((M.Φ_level _ _ _ hj).trans (M.Φ_mono _ hx))
        · exact (M.Φ_level _ _ _ hj).trans (M.Φ_mono _ hx)
      · rw [hym]
        rcases lt_or_eq_of_le hj with hlt | heq
        · unfold step; split_ifs
          · exact (M.Ψ_le_Φ _ _).trans ((M.Φ_le_Ψ _ _ _ hlt).trans (M.Ψ_mono _ hx))
          · exact (M.Φ_le_Ψ _ _ _ hlt).trans (M.Ψ_mono _ hx)
        · have hfeas : M.F (g - 1) (M.Ψ g x) := by
            have := σ.feas (t + 1); rw [hjm, hym, ← heq] at this
            exact M.F_down _ _ _ (M.Ψ_mono _ hx) this
          have hg : 0 < g := heq ▸ hpos
          unfold step; rw [if_pos ⟨hg, hfeas⟩]; simp only; rw [← heq]; exact M.Ψ_mono _ hx

/-- The planner's own trajectory is a feasible schedule. -/
noncomputable def trajSched (p0 : ℕ × S) (h0 : M.F p0.1 p0.2) : Sched M where
  j t := (traj M p0 t).1
  y t := (traj M p0 t).2
  move t := by
    have e : traj M p0 (t + 1) = step M (traj M p0 t) := rfl
    simp only [e]; unfold step; split_ifs with hc
    · exact Or.inr ⟨hc.1, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  feas t := by
    induction t with
    | zero => exact h0
    | succ t ih => exact step_feas M ih

/-- **Longer or deeper never surfaces earlier**: a planner run from a higher state or a deeper start
level is never ahead. -/
theorem mono_start {p0 p1 : ℕ × S} (h0 : M.F p0.1 p0.2) (h1 : M.F p1.1 p1.2) (hj : p0.1 ≤ p1.1)
    (hx : p0.2 ≤ p1.2) (t : ℕ) : (traj M p0 t).1 ≤ (traj M p1 t).1 :=
  (dominates M p0 h0 (trajSched M p1 h1) hj hx t).1

/-- **Time consistency.** -/
theorem traj_shift (p0 : ℕ × S) (s t : ℕ) : traj M p0 (s + t) = traj M (traj M p0 s) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (step M) ih

/-- **Looser ceilings never surface later** (e.g. a higher GF schedule). -/
theorem looser (M' : Model S) (hΦ : M.Φ = M'.Φ) (hΨ : M.Ψ = M'.Ψ) (hF : ∀ j x, M.F j x → M'.F j x)
    (p0 : ℕ × S) (h0 : M.F p0.1 p0.2) (t : ℕ) : (traj M' p0 t).1 ≤ (traj M p0 t).1 := by
  let σ : Sched M' :=
    { j := fun t => (traj M p0 t).1
      y := fun t => (traj M p0 t).2
      move := fun t => by
        rcases (trajSched M p0 h0).move t with ⟨a, b⟩ | ⟨a, b, c⟩
        · exact Or.inl ⟨a, by rw [← hΦ]; exact b⟩
        · exact Or.inr ⟨a, b, by rw [← hΨ]; exact c⟩
      feas := fun t => hF _ _ ((trajSched M p0 h0).feas t) }
  exact (dominates M' p0 (hF _ _ h0) σ le_rfl le_rfl t).1

end Marsh.Finite
