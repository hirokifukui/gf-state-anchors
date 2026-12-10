import Marsh.Severity

/-!
# Which state-keyed rules can be guaranteed monotone?

A planner chooses its ceilings at the start of the ascent from a key computed from the start
state, and keeps them for the ascent. The tissue dynamics are common to all keys.

* **Sufficiency.** If a heavier start never gets looser ceilings than a lighter one, the planner
  is start-monotone for *every* admissible dynamics.
* **Necessity.** If some heavier start is allowed to leave a stop where a lighter start at the
  same depth is held, then there is an admissible dynamics (tissues unchanged over one step, which
  satisfies every axiom) under which the heavier dive is shallower than the lighter one after one
  step. Monotonicity then cannot follow from the structure of the model: it would depend on the
  particular numbers.
-/

namespace Marsh.Finite

variable {S : Type*} [Preorder S] {K : Type*}

/-- Tissues unchanged over a step: an admissible dynamics for any downward-closed ceilings. -/
def frozenModel (F : ℕ → S → Prop) (hF : ∀ j x y, x ≤ y → F j y → F j x) : Model S where
  Φ _ x := x
  Ψ _ x := x
  F := F
  Φ_mono _ _ _ h := h
  Ψ_mono _ _ _ h := h
  Ψ_le_Φ _ _ := le_rfl
  Φ_level _ _ _ _ := le_rfl
  Φ_le_Ψ _ _ _ _ := le_rfl
  F_down := hF
  F_stay _ _ h := h

/-- **Sufficiency.** A family of models with common dynamics, selected by a key of the start
state; a heavier start never gets looser ceilings. Then a heavier start surfaces no earlier. -/
theorem keyed_monotone (M : K → Model S) (κ : S → K)
    (hΦ : ∀ k k', (M k).Φ = (M k').Φ) (hΨ : ∀ k k', (M k).Ψ = (M k').Ψ)
    (hanti : ∀ x₀ x₁, x₀ ≤ x₁ → ∀ j y, (M (κ x₁)).F j y → (M (κ x₀)).F j y)
    {p₀ p₁ : ℕ × S} (h₀ : (M (κ p₀.2)).F p₀.1 p₀.2) (h₁ : (M (κ p₁.2)).F p₁.1 p₁.2)
    (hj : p₀.1 ≤ p₁.1) (hx : p₀.2 ≤ p₁.2) (t : ℕ) :
    (traj (M (κ p₀.2)) p₀ t).1 ≤ (traj (M (κ p₁.2)) p₁ t).1 := by
  have h₁' : (M (κ p₀.2)).F p₁.1 p₁.2 := hanti _ _ hx _ _ h₁
  exact (mono_start (M (κ p₀.2)) h₀ h₁' hj hx t).trans
    (looser (M (κ p₁.2)) (M (κ p₀.2)) (hΦ _ _) (hΨ _ _) (hanti _ _ hx) p₁ h₁ t)

/-- A visible loosening: at the same level, both starts clear their current stop, the heavier
start may move up one level under its own ceilings, the lighter one may not under its own. -/
def VisibleLoosening (F : K → ℕ → S → Prop) (κ : S → K) : Prop :=
  ∃ x₀ x₁ j, x₀ ≤ x₁ ∧ F (κ x₀) (j + 1) x₀ ∧ F (κ x₁) (j + 1) x₁ ∧
    F (κ x₁) j x₁ ∧ ¬ F (κ x₀) j x₀

/-- **Necessity.** A visible loosening yields, under the admissible frozen dynamics, two feasible
starts at the same depth, the heavier one no lower, after which the heavier dive is strictly
shallower. -/
theorem visible_loosening_breaks (F : K → ℕ → S → Prop) (κ : S → K)
    (hF : ∀ k j x y, x ≤ y → F k j y → F k j x) (hv : VisibleLoosening F κ) :
    ∃ p₀ p₁ : ℕ × S, p₀.1 = p₁.1 ∧ p₀.2 ≤ p₁.2 ∧
      (frozenModel (F (κ p₀.2)) (hF _)).F p₀.1 p₀.2 ∧
      (frozenModel (F (κ p₁.2)) (hF _)).F p₁.1 p₁.2 ∧
      (traj (frozenModel (F (κ p₁.2)) (hF _)) p₁ 1).1
        < (traj (frozenModel (F (κ p₀.2)) (hF _)) p₀ 1).1 := by
  obtain ⟨x₀, x₁, j, hx, f₀, f₁, up₁, nup₀⟩ := hv
  refine ⟨(j + 1, x₀), (j + 1, x₁), rfl, hx, f₀, f₁, ?_⟩
  have e₁ : traj (frozenModel (F (κ x₁)) (hF _)) (j + 1, x₁) 1 = (j, x₁) := by
    show step _ (j + 1, x₁) = _
    unfold step
    rw [if_pos ⟨Nat.succ_pos j, up₁⟩]
    rfl
  have e₀ : traj (frozenModel (F (κ x₀)) (hF _)) (j + 1, x₀) 1 = (j + 1, x₀) := by
    show step _ (j + 1, x₀) = _
    unfold step
    rw [if_neg (fun h => nup₀ h.2)]
    rfl
  simp only [e₀, e₁]
  omega

/-- **Characterization (one direction each way).** For downward-closed keyed ceilings:
monotone for every admissible dynamics ⇒ no visible loosening; and no loosening along the key
(heavier start ⇒ ceilings contained in the lighter start's) ⇒ monotone for every admissible
dynamics (`keyed_monotone`). -/
theorem monotone_all_dynamics_no_loosening (F : K → ℕ → S → Prop) (κ : S → K)
    (hF : ∀ k j x y, x ≤ y → F k j y → F k j x)
    (hmono : ∀ (Φ Ψ : ℕ → S → S) (M : K → Model S), (∀ k, (M k).F = F k) →
      (∀ k, (M k).Φ = Φ) → (∀ k, (M k).Ψ = Ψ) →
      ∀ p₀ p₁ : ℕ × S, (M (κ p₀.2)).F p₀.1 p₀.2 → (M (κ p₁.2)).F p₁.1 p₁.2 →
        p₀.1 ≤ p₁.1 → p₀.2 ≤ p₁.2 → ∀ t, (traj (M (κ p₀.2)) p₀ t).1 ≤ (traj (M (κ p₁.2)) p₁ t).1) :
    ¬ VisibleLoosening F κ := by
  intro hv
  obtain ⟨p₀, p₁, hj, hx, f₀, f₁, hlt⟩ := visible_loosening_breaks F κ hF hv
  have := hmono (fun _ x => x) (fun _ x => x) (fun k => frozenModel (F k) (hF k))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) p₀ p₁ f₀ f₁ hj.le hx 1
  omega

/-- **One-step criterion, any dynamics.** If after the ascent ramp the heavier state clears the
next level under its own ceilings while the lighter state does not under its own, the heavier dive
is strictly shallower after one step. This holds for every model, not only the frozen one. -/
theorem one_step_reversal (M₀ M₁ : Model S) {x₀ x₁ : S} (j : ℕ)
    (up₁ : M₁.F j (M₁.Ψ (j + 1) x₁)) (nup₀ : ¬ M₀.F j (M₀.Ψ (j + 1) x₀)) :
    (traj M₁ (j + 1, x₁) 1).1 < (traj M₀ (j + 1, x₀) 1).1 := by
  have e₁ : traj M₁ (j + 1, x₁) 1 = (j, M₁.Ψ (j + 1) x₁) := by
    show step _ (j + 1, x₁) = _
    unfold step
    rw [if_pos ⟨Nat.succ_pos j, up₁⟩]
    rfl
  have e₀ : traj M₀ (j + 1, x₀) 1 = (j + 1, M₀.Φ (j + 1) x₀) := by
    show step _ (j + 1, x₀) = _
    unfold step
    rw [if_neg (fun h => nup₀ h.2)]
  rw [e₀, e₁]
  exact Nat.lt_succ_self j

end Marsh.Finite
