import Mathlib

/-!
# Marsh (arXiv:2510.17551v5), Corollary (critical rates)

A real exponential sum `∑_{a ∈ A} c a · exp ((a - s) x)` with distinct exponents and a
nonzero coefficient has at most `|A| - 1` real zeros (Rolle + induction).
The derivative of the segmented terminal pressure in `k` is such a sum with `m`
exponents, so it has at most `m - 1` critical rates.
-/

open Real Set Finset

namespace Marsh

/-- Exponential sum with exponents `a ∈ A`, coefficients `c`, shifted by `s`. -/
noncomputable def esum (A : Finset ℝ) (c : ℝ → ℝ) (s x : ℝ) : ℝ :=
  ∑ a ∈ A, c a * exp ((a - s) * x)

lemma hasDerivAt_esum (A : Finset ℝ) (c : ℝ → ℝ) (s x : ℝ) :
    HasDerivAt (esum A c s) (esum A (fun a => c a * (a - s)) s x) x := by
  unfold esum
  have : ∀ a ∈ A, HasDerivAt (fun y => c a * exp ((a - s) * y))
      (c a * (a - s) * exp ((a - s) * x)) x := by
    intro a _
    have h := (((hasDerivAt_id x).const_mul (a - s)).exp).const_mul (c a)
    convert h using 1; simp; ring
  have h := HasDerivAt.sum this
  convert h using 1
  ext y; simp

lemma continuous_esum (A : Finset ℝ) (c : ℝ → ℝ) (s : ℝ) : Continuous (esum A c s) := by
  unfold esum; fun_prop

lemma esum_shift (A : Finset ℝ) (c : ℝ → ℝ) (s t x : ℝ) :
    esum A c s x = exp ((t - s) * x) * esum A c t x := by
  unfold esum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_left_comm, ← exp_add]; ring_nf

lemma esum_shift_eq_zero_iff (A : Finset ℝ) (c : ℝ → ℝ) (s t x : ℝ) :
    esum A c s x = 0 ↔ esum A c t x = 0 := by
  rw [esum_shift A c s t x]; simp [(exp_pos _).ne']

/-- **Zero count for exponential sums.** -/
theorem esum_zeros (A : Finset ℝ) :
    ∀ (c : ℝ → ℝ) (s : ℝ), (∃ a ∈ A, c a ≠ 0) →
      ∀ Z : Finset ℝ, (∀ z ∈ Z, esum A c s z = 0) → Z.card + 1 ≤ A.card := by
  induction A using Finset.induction_on with
  | empty => intro c s ⟨a, ha, _⟩; simp at ha
  | @insert a0 A ha0 ih =>
    intro c s hc Z hZ
    rw [card_insert_of_notMem ha0]
    by_cases hA : ∃ a ∈ A, c a ≠ 0
    · -- g := esum (insert a0 A) c a0 = c a0 + esum A c a0, and g' = esum A c' a0
      set c' : ℝ → ℝ := fun a => c a * (a - a0)
      have hc' : ∃ a ∈ A, c' a ≠ 0 := by
        obtain ⟨a, ha, hca⟩ := hA
        refine ⟨a, ha, mul_ne_zero hca (sub_ne_zero.mpr ?_)⟩
        rintro rfl; exact ha0 ha
      have hfin : {x | esum A c' a0 x = 0}.Finite := by
        by_contra hinf
        obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf A.card
        have := ih c' a0 hc' t (fun z hz => ht hz)
        omega
      have hderiv : ∀ x, deriv (esum (insert a0 A) c a0) x = esum A c' a0 x := by
        intro x
        rw [(hasDerivAt_esum (insert a0 A) c a0 x).deriv]
        unfold esum
        rw [sum_insert ha0]; simp [c']
      have hZ' : ∀ z ∈ Z, esum (insert a0 A) c a0 z = 0 := fun z hz =>
        (esum_shift_eq_zero_iff _ c s a0 z).mp (hZ z hz)
      have key : Z.card ≤ hfin.toFinset.card + 1 := by
        refine Finset.card_le_of_interleaved fun x hx y hy hxy _ => ?_
        obtain ⟨z, hz, hz0⟩ := exists_deriv_eq_zero hxy
          (continuous_esum _ c a0).continuousOn ((hZ' x hx).trans (hZ' y hy).symm)
        refine ⟨z, ?_, hz.1, hz.2⟩
        rw [Set.Finite.mem_toFinset]
        show esum A c' a0 z = 0
        rw [← hderiv]; exact hz0
      have := ih c' a0 hc' hfin.toFinset (fun z hz => by
        rw [Set.Finite.mem_toFinset] at hz; exact hz)
      omega
    · -- only the a0 coefficient survives, so there are no zeros
      push Not at hA
      obtain ⟨a, ha, hca⟩ := hc
      have ha' : a = a0 := by
        rcases mem_insert.mp ha with h | h
        · exact h
        · exact absurd (hA a h) hca
      subst ha'
      have hZe : Z = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        have h := hZ z hz
        unfold esum at h
        rw [sum_insert ha0, Finset.sum_eq_zero (fun b hb => by rw [hA b hb, zero_mul]),
          add_zero] at h
        exact (mul_ne_zero hca (exp_pos _).ne') h
      simp [hZe]

/-- **Corollary (finite critical rates).** If the rate derivative of the terminal pressure is
an exponential sum with `m` distinct exponents and is not identically zero, it has at most
`m - 1` zeros. -/
theorem critical_rates_le (A : Finset ℝ) (c : ℝ → ℝ) (s : ℝ) (hc : ∃ a ∈ A, c a ≠ 0)
    (Z : Finset ℝ) (hZ : ∀ z ∈ Z, esum A c s z = 0) : Z.card ≤ A.card - 1 := by
  have := esum_zeros A c s hc Z hZ; omega

/-- The zero set is finite. -/
theorem esum_zeroSet_finite (A : Finset ℝ) (c : ℝ → ℝ) (s : ℝ) (hc : ∃ a ∈ A, c a ≠ 0) :
    {x | esum A c s x = 0}.Finite := by
  by_contra hinf
  obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf A.card
  have := esum_zeros A c s hc t (fun z hz => ht hz)
  omega

end Marsh
