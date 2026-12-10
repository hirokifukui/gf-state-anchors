import Mathlib

/-!
# Marsh (arXiv:2510.17551v5), Proposition (exponential exact label frontier)

Menus `{0, 2^j δ}`, `j < m`: a subset `A` gives dwell `δ s_A`, `s_A = ∑_{j ∈ A} 2^j`,
label `(C₀ + δ s_A, P₀ e^{-k δ s_A})`. All `2^m` labels are pairwise nondominated, and each is
the unique optimum of some scalarisation `s ↦ s + λ P₀ e^{-k s}`.
-/

open Real Finset

namespace Marsh

/-- Binary subset sum. -/
def ssum (A : Finset ℕ) : ℕ := ∑ j ∈ A, 2 ^ j

lemma ssum_injective : Function.Injective ssum := Finset.geomSum_injective le_rfl

/-- Label of a subset: (cost, terminal tissue). -/
noncomputable def label (C0 P0 k δ : ℝ) (A : Finset ℕ) : ℝ × ℝ :=
  (C0 + δ * ssum A, P0 * exp (-(k * (δ * ssum A))))

/-- Distinct subsets give pairwise nondominated labels. -/
theorem label_nondominated {C0 P0 k δ : ℝ} (hP : 0 < P0) (hk : 0 < k) (hδ : 0 < δ)
    {A B : Finset ℕ} (hAB : A ≠ B) :
    ¬ ((label C0 P0 k δ A).1 ≤ (label C0 P0 k δ B).1 ∧ (label C0 P0 k δ A).2 ≤ (label C0 P0 k δ B).2) := by
  have hne : (ssum A : ℝ) ≠ ssum B := by
    intro h; exact hAB (ssum_injective (by exact_mod_cast h))
  rintro ⟨h1, h2⟩
  simp only [label] at h1 h2
  have hlt : (ssum A : ℝ) < ssum B := lt_of_le_of_ne (by nlinarith) hne
  have : exp (-(k * (δ * ssum B))) < exp (-(k * (δ * ssum A))) :=
    exp_lt_exp.mpr (by nlinarith [mul_lt_mul_of_pos_left hlt (mul_pos hk hδ)])
  nlinarith [mul_lt_mul_of_pos_left this hP]

/-- The `2^m` subsets of `{0, …, m-1}` give `2^m` distinct labels. -/
theorem label_card {C0 P0 k δ : ℝ} (hP : 0 < P0) (hk : 0 < k) (hδ : 0 < δ) (m : ℕ) :
    ((range m).powerset.image (label C0 P0 k δ)).card = 2 ^ m := by
  rw [card_image_of_injective, card_powerset, card_range]
  intro A B h
  by_contra hAB
  exact label_nondominated hP hk hδ hAB (by rw [h]; exact ⟨le_rfl, le_rfl⟩)

/-- Every label is the unique minimiser of a scalarisation with `λ = e^{k s₀}/(k P₀)`. -/
theorem label_scalarised {P0 k s0 : ℝ} (hP : 0 < P0) (hk : 0 < k) (s : ℝ) (hs : s ≠ s0) :
    s0 + exp (k * s0) / (k * P0) * (P0 * exp (-(k * s0)))
      < s + exp (k * s0) / (k * P0) * (P0 * exp (-(k * s))) := by
  have e1 : exp (k * s0) / (k * P0) * (P0 * exp (-(k * s0))) = 1 / k := by
    rw [show exp (k * s0) / (k * P0) * (P0 * exp (-(k * s0)))
        = exp (k * s0 + -(k * s0)) / k by rw [exp_add]; field_simp]
    simp
  have e2 : exp (k * s0) / (k * P0) * (P0 * exp (-(k * s))) = exp (k * (s0 - s)) / k := by
    rw [show k * (s0 - s) = k * s0 + -(k * s) by ring, exp_add]; field_simp
  rw [e1, e2]
  have h := add_one_lt_exp (show k * (s0 - s) ≠ 0 from mul_ne_zero hk.ne' (sub_ne_zero.mpr hs.symm))
  have h2 := div_lt_div_of_pos_right h hk
  have e3 : (k * (s0 - s) + 1) / k = s0 - s + 1 / k := by field_simp
  linarith

end Marsh
