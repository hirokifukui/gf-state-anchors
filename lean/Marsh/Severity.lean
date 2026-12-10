import Marsh.Stricter

/-!
# A severity-keyed GF rule

The GF schedule is chosen at the start of the ascent from a severity key: the surfacing time
of a reference planner (for instance the planner with GF 100) from the current state. The key
is frozen for the ascent. A heavier dive has a larger key, hence a stricter schedule, hence a
later surfacing.
-/

namespace Marsh.Gen

variable {n : ℕ} (p : Params n)

/-- Surfacing step of a finite-rate planner, given that it surfaces. -/
noncomputable def sTime (M : Finite.Model (Fin n → ℝ)) (p₀ : ℕ × (Fin n → ℝ))
    (h : ∃ t, (Finite.traj M p₀ t).1 = 0) : ℕ :=
  Nat.find h

/-- If one planner is never shallower than another at any step, it surfaces no earlier. -/
lemma sTime_mono (M₁ M₂ : Finite.Model (Fin n → ℝ)) {p₀ p₁ : ℕ × (Fin n → ℝ)}
    (h₀ : ∃ t, (Finite.traj M₁ p₀ t).1 = 0) (h₁ : ∃ t, (Finite.traj M₂ p₁ t).1 = 0)
    (hle : ∀ t, (Finite.traj M₁ p₀ t).1 ≤ (Finite.traj M₂ p₁ t).1) :
    sTime M₁ p₀ h₀ ≤ sTime M₂ p₁ h₁ := by
  unfold sTime
  apply Nat.find_min'
  have h := Nat.find_spec h₁
  have := hle (Nat.find h₁)
  omega

/-- **Severity-keyed rule.** The key of a start is the surfacing step of the reference planner
(schedule `gfRef`); the rule `R` maps a larger key to a stricter schedule. A heavier start
(deeper level, every compartment at least as high) gets a key at least as large, and the
planner with its keyed schedule surfaces no earlier. -/
theorem severity_monotone (dt : ℝ) (hdt : 0 < dt) (gfRef : ℝ → ℝ) (hsRef : HoldSafe p gfRef)
    (R : GFRule p ℕ) {p₀ p₁ : ℕ × (Fin n → ℝ)}
    (r₀ : (model p dt hdt gfRef hsRef).F p₀.1 p₀.2) (r₁ : (model p dt hdt gfRef hsRef).F p₁.1 p₁.2)
    (s₀ : ∃ t, (Finite.traj (model p dt hdt gfRef hsRef).toModel p₀ t).1 = 0)
    (s₁ : ∃ t, (Finite.traj (model p dt hdt gfRef hsRef).toModel p₁ t).1 = 0)
    (h₀ : (model p dt hdt (R.gf (sTime (model p dt hdt gfRef hsRef).toModel p₀ s₀))
      (R.safe _)).F p₀.1 p₀.2)
    (h₁ : (model p dt hdt (R.gf (sTime (model p dt hdt gfRef hsRef).toModel p₁ s₁))
      (R.safe _)).F p₁.1 p₁.2)
    (hj : p₀.1 ≤ p₁.1) (hx : p₀.2 ≤ p₁.2) (t : ℕ) :
    (Finite.traj (model p dt hdt (R.gf (sTime (model p dt hdt gfRef hsRef).toModel p₀ s₀))
        (R.safe _)).toModel p₀ t).1
      ≤ (Finite.traj (model p dt hdt (R.gf (sTime (model p dt hdt gfRef hsRef).toModel p₁ s₁))
        (R.safe _)).toModel p₁ t).1 := by
  have hk : sTime (model p dt hdt gfRef hsRef).toModel p₀ s₀
      ≤ sTime (model p dt hdt gfRef hsRef).toModel p₁ s₁ :=
    sTime_mono _ _ s₀ s₁ (fun t => gen_mono_start p dt hdt gfRef hsRef r₀ r₁ hj hx t)
  exact rule_monotone p R dt hdt hk h₀ h₁ hj hx t

/-- **Frozen key, consistent plan.** With the key frozen at the start of the ascent, the plan is
time consistent. -/
theorem severity_consistent (dt : ℝ) (hdt : 0 < dt) (R : GFRule p ℕ) (k : ℕ)
    (p₀ : ℕ × (Fin n → ℝ)) (s t : ℕ) :
    Finite.traj (model p dt hdt (R.gf k) (R.safe k)).toModel p₀ (s + t)
      = Finite.traj (model p dt hdt (R.gf k) (R.safe k)).toModel
          (Finite.traj (model p dt hdt (R.gf k) (R.safe k)).toModel p₀ s) t :=
  gen_consistent p dt hdt (R.gf k) (R.safe k) p₀ s t

end Marsh.Gen
