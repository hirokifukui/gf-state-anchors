import Marsh.GeneralZHL

/-!
# Heavier dives, stricter GF

A GF schedule chosen from a plan (or from an exposure index) that becomes stricter as the plan
(index) becomes heavier never lets a heavier dive surface earlier: the two effects — a higher
tissue state and a stricter ceiling — point the same way.
-/

namespace Marsh.Gen

variable {n : ℕ} (p : Params n)

/-- **Stricter GF and heavier start never surface earlier.** -/
theorem gen_stricter_heavier (dt : ℝ) (hdt : 0 < dt) (gf₁ gf₂ : ℝ → ℝ)
    (hs₁ : HoldSafe p gf₁) (hs₂ : HoldSafe p gf₂) (hle : ∀ s, gf₂ s ≤ gf₁ s)
    {p₀ p₁ : ℕ × (Fin n → ℝ)} (h₀ : (model p dt hdt gf₁ hs₁).F p₀.1 p₀.2)
    (h₁ : (model p dt hdt gf₂ hs₂).F p₁.1 p₁.2) (hj : p₀.1 ≤ p₁.1) (hx : p₀.2 ≤ p₁.2) (t : ℕ) :
    (Finite.traj (model p dt hdt gf₁ hs₁).toModel p₀ t).1
      ≤ (Finite.traj (model p dt hdt gf₂ hs₂).toModel p₁ t).1 := by
  have h₁' : (model p dt hdt gf₁ hs₁).F p₁.1 p₁.2 := fun i =>
    (h₁ i).trans (tol_gf_mono p i (p.stop_nonneg _) (hle _))
  exact (gen_mono_start p dt hdt gf₁ hs₁ h₀ h₁' hj hx t).trans
    (gen_conservative p dt hdt gf₂ gf₁ hs₂ hle p₁ h₁ t)

/-- A rule assigning a GF schedule to a key (safety level, plan, or exposure index). -/
structure GFRule (K : Type*) [Preorder K] where
  gf : K → ℝ → ℝ
  safe : ∀ k, HoldSafe p (gf k)
  /-- heavier key ⇒ stricter schedule -/
  anti : ∀ {k k'}, k ≤ k' → ∀ s, gf k' s ≤ gf k s

/-- **A heavier key with a heavier (or equal) dive never surfaces earlier.** -/
theorem rule_monotone {K : Type*} [Preorder K] (R : GFRule p K) (dt : ℝ) (hdt : 0 < dt)
    {k k' : K} (hk : k ≤ k') {p₀ p₁ : ℕ × (Fin n → ℝ)}
    (h₀ : (model p dt hdt (R.gf k) (R.safe k)).F p₀.1 p₀.2)
    (h₁ : (model p dt hdt (R.gf k') (R.safe k')).F p₁.1 p₁.2)
    (hj : p₀.1 ≤ p₁.1) (hx : p₀.2 ≤ p₁.2) (t : ℕ) :
    (Finite.traj (model p dt hdt (R.gf k) (R.safe k)).toModel p₀ t).1
      ≤ (Finite.traj (model p dt hdt (R.gf k') (R.safe k')).toModel p₁ t).1 :=
  gen_stricter_heavier p dt hdt _ _ (R.safe k) (R.safe k') (R.anti hk) h₀ h₁ hj hx t

/-- **The largest antitone minorant**: any GF assignment can be made stricter-with-heavier by
taking, at each key, the strictest value over all lighter-or-equal keys. -/
noncomputable def antitoneMinorant {K : Type*} [Preorder K] (f : K → ℝ → ℝ)
    (hb : ∀ s, BddBelow (Set.range fun k => f k s)) : K → ℝ → ℝ :=
  fun k s => ⨅ k' : {k' : K // k' ≤ k}, f k'.1 s

lemma antitoneMinorant_le {K : Type*} [Preorder K] (f : K → ℝ → ℝ)
    (hb : ∀ s, BddBelow (Set.range fun k => f k s)) (k : K) (s : ℝ) :
    antitoneMinorant f hb k s ≤ f k s := by
  unfold antitoneMinorant
  have hb' : BddBelow (Set.range fun k' : {k' : K // k' ≤ k} => f k'.1 s) := by
    obtain ⟨m, hm⟩ := hb s
    exact ⟨m, by rintro _ ⟨k', rfl⟩; exact hm ⟨k'.1, rfl⟩⟩
  exact ciInf_le hb' ⟨k, le_rfl⟩

lemma antitoneMinorant_anti {K : Type*} [Preorder K] (f : K → ℝ → ℝ)
    (hb : ∀ s, BddBelow (Set.range fun k => f k s)) {k k' : K} (hk : k ≤ k') (s : ℝ) :
    antitoneMinorant f hb k' s ≤ antitoneMinorant f hb k s := by
  unfold antitoneMinorant
  have hb' : BddBelow (Set.range fun k'' : {k'' : K // k'' ≤ k'} => f k''.1 s) := by
    obtain ⟨m, hm⟩ := hb s
    exact ⟨m, by rintro _ ⟨k'', rfl⟩; exact hm ⟨k''.1, rfl⟩⟩
  haveI : Nonempty {j : K // j ≤ k} := ⟨⟨k, le_rfl⟩⟩
  exact le_ciInf fun j => ciInf_le hb' ⟨j.1, j.2.trans hk⟩

lemma le_antitoneMinorant {K : Type*} [Preorder K] (f : K → ℝ → ℝ)
    (hb : ∀ s, BddBelow (Set.range fun k => f k s)) (g : K → ℝ → ℝ)
    (hg : ∀ k s, g k s ≤ f k s) (hga : ∀ {k k'}, k ≤ k' → ∀ s, g k' s ≤ g k s) (k : K) (s : ℝ) :
    g k s ≤ antitoneMinorant f hb k s := by
  unfold antitoneMinorant
  haveI : Nonempty {j : K // j ≤ k} := ⟨⟨k, le_rfl⟩⟩
  exact le_ciInf fun j => (hga j.2 s).trans (hg j.1 s)

end Marsh.Gen
