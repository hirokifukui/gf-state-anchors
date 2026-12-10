import Marsh.Flow

/-!
# Greedy dominance under history-free ceilings

Abstract whole-minute planning on a grid of levels (`0` = surface, larger = deeper).
`Φ j` is one minute at level `j`, `F j x` says the state `x` may be at level `j`.
If `Φ` is monotone in the state and in the level, and `F` is downward closed in the state
(history-free ceilings; no monotonicity of the ceiling in depth is needed), the greedy planner (always the shallowest
feasible level) keeps the componentwise lowest state and the shallowest level among all
feasible schedules. Hence no voluntary stop and no shorter exposure can make any other schedule
surface earlier, and the greedy surfacing time is monotone in the initial state.
-/

namespace Marsh.Greedy

variable {S : Type*} [Preorder S]

/-- History-free planning data. -/
structure Model (S : Type*) [Preorder S] where
  Φ : ℕ → S → S
  F : ℕ → S → Prop
  Φ_mono : ∀ j, Monotone (Φ j)
  Φ_level : ∀ j j' x, j ≤ j' → Φ j x ≤ Φ j' x
  F_down : ∀ j x y, x ≤ y → F j y → F j x

variable (M : Model S)

open Classical in
/-- Shallowest feasible level (`0` by convention if none is feasible). -/
noncomputable def glev (x : S) : ℕ := if h : ∃ j, M.F j x then Nat.find h else 0

lemma glev_spec {x : S} (h : ∃ j, M.F j x) : M.F (glev M x) x := by
  classical
  unfold glev; rw [dif_pos h]; exact Nat.find_spec h

lemma glev_le {x : S} {j : ℕ} (h : M.F j x) : glev M x ≤ j := by
  classical
  unfold glev; rw [dif_pos ⟨j, h⟩]; exact Nat.find_min' _ h

/-- Greedy trajectory. -/
noncomputable def gtraj (x0 : S) : ℕ → S
  | 0 => x0
  | t + 1 => M.Φ (glev M (gtraj x0 t)) (gtraj x0 t)

/-- A feasible schedule: levels `j`, states `y`. -/
structure Sched (M : Model S) where
  j : ℕ → ℕ
  y : ℕ → S
  step : ∀ t, y (t + 1) = M.Φ (j t) (y t)
  feas : ∀ t, M.F (j t) (y t)

/-- **Greedy dominance.** -/
theorem greedy_dominates (x0 : S) (σ : Sched M) (h0 : x0 ≤ σ.y 0) :
    ∀ t, gtraj M x0 t ≤ σ.y t ∧ glev M (gtraj M x0 t) ≤ σ.j t := by
  have key : ∀ t, gtraj M x0 t ≤ σ.y t := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih =>
      have hl : glev M (gtraj M x0 t) ≤ σ.j t := glev_le M (M.F_down _ _ _ ih (σ.feas t))
      show M.Φ (glev M (gtraj M x0 t)) (gtraj M x0 t) ≤ σ.y (t + 1)
      rw [σ.step t]
      exact (M.Φ_level _ _ _ hl).trans (M.Φ_mono _ ih)
  exact fun t => ⟨key t, glev_le M (M.F_down _ _ _ (key t) (σ.feas t))⟩

/-- The greedy schedule from `x1`, given that every greedy state has a feasible level. -/
noncomputable def greedySched (x1 : S) (hx : ∀ t, ∃ j, M.F j (gtraj M x1 t)) : Sched M where
  j t := glev M (gtraj M x1 t)
  y := gtraj M x1
  step _ := rfl
  feas t := glev_spec M (hx t)

/-- **No voluntary stop helps**: whenever any feasible schedule from a state at least as high is at
the surface, the greedy schedule is at the surface too. -/
theorem greedy_surfaces_first (x0 : S) (σ : Sched M) (h0 : x0 ≤ σ.y 0) (t : ℕ)
    (ht : σ.j t = 0) : glev M (gtraj M x0 t) = 0 :=
  Nat.le_zero.mp ((greedy_dominates M x0 σ h0 t).2.trans ht.le)

/-- **No bottom-time paradox**: a higher initial state never lets the greedy planner surface earlier. -/
theorem greedy_mono_init {x0 x1 : S} (h : x0 ≤ x1) (hx : ∀ t, ∃ j, M.F j (gtraj M x1 t))
    (t : ℕ) : gtraj M x0 t ≤ gtraj M x1 t ∧ glev M (gtraj M x0 t) ≤ glev M (gtraj M x1 t) :=
  greedy_dominates M x0 (greedySched M x1 hx) h t

/-- **More conservative settings never give a shorter plan**: if every state feasible under `M` is
feasible under `M'` (same exposures), the greedy planner under `M'` keeps a lower state and a
shallower level than the greedy planner under `M`. -/
theorem greedy_looser (M M' : Model S) (hΦ : M.Φ = M'.Φ) (hF : ∀ j x, M.F j x → M'.F j x)
    (x0 : S) (hx : ∀ t, ∃ j, M.F j (gtraj M x0 t)) (t : ℕ) :
    gtraj M' x0 t ≤ gtraj M x0 t ∧ glev M' (gtraj M' x0 t) ≤ glev M (gtraj M x0 t) := by
  let σ : Sched M' :=
    { j := fun t => glev M (gtraj M x0 t)
      y := gtraj M x0
      step := fun t => by show M.Φ _ _ = _; rw [hΦ]
      feas := fun t => hF _ _ (glev_spec M (hx t)) }
  exact greedy_dominates M' x0 σ le_rfl t

/-- **Time consistency (Bellman).** Re-planning from the state reached by following the greedy plan
for `s` minutes reproduces the remainder of the plan. -/
theorem gtraj_shift (x0 : S) (s t : ℕ) : gtraj M x0 (s + t) = gtraj M (gtraj M x0 s) t := by
  induction t with
  | zero => rfl
  | succ t ih => show M.Φ _ _ = M.Φ _ _; rw [← ih]; rfl

theorem glev_shift (x0 : S) (s t : ℕ) :
    glev M (gtraj M x0 (s + t)) = glev M (gtraj M (gtraj M x0 s) t) := by rw [gtraj_shift]

/-! ### The stop-by-stop planner is the greedy planner when ceilings deepen with depth -/

/-- Levels `i..j` are all feasible: a stop-by-stop ascent from `j` can reach `i` at once. -/
def Reach (x : S) (j i : ℕ) : Prop := i ≤ j ∧ ∀ l, i ≤ l → l ≤ j → M.F l x

/-- If ceilings are monotone in depth (`F` upward closed in the level), the shallowest level a
stop-by-stop ascent from a feasible level `j` reaches is exactly the greedy level. -/
theorem reach_glev (hup : ∀ j j' x, j ≤ j' → M.F j x → M.F j' x) {x : S} {j : ℕ}
    (hj : M.F j x) : Reach M x j (glev M x) ∧ ∀ i, Reach M x j i → glev M x ≤ i := by
  refine ⟨⟨glev_le M hj, fun l hl _ => hup _ _ _ hl (glev_spec M ⟨j, hj⟩)⟩, fun i hi => ?_⟩
  exact glev_le M (hi.2 i le_rfl hi.1)

/-- If holding at a feasible level keeps it feasible, the greedy level never increases: the greedy
planner never needs to descend, so a stop-by-stop planner follows it exactly. -/
theorem glev_noninc (hstay : ∀ j x, M.F j x → M.F j (M.Φ j x)) (x : S) (hx : ∃ j, M.F j x) :
    glev M (M.Φ (glev M x) x) ≤ glev M x :=
  glev_le M (hstay _ _ (glev_spec M hx))

end Marsh.Greedy
