import Marsh.Flow

/-!
# Marsh (arXiv:2510.17551v5), Corollary (critical rates), segmented form

For a one-compartment segmented input with positive durations, the terminal pressure
`k ↦ run k p₀ l` is `q_m + ∑_j d_j e^{-k R_j}` with distinct remaining times `R_j`;
its rate derivative has at most `m - 1` zeros unless it vanishes identically.
-/

open Real Set

namespace Marsh

/-! ### Exponential sums indexed by a list of (exponent, coefficient) pairs -/

/-- `∑ (a,c) ∈ P, c · exp ((a - s) x)`. -/
noncomputable def lsum (P : List (ℝ × ℝ)) (s x : ℝ) : ℝ :=
  (P.map fun p => p.2 * exp ((p.1 - s) * x)).sum

@[simp] lemma lsum_nil (s x : ℝ) : lsum [] s x = 0 := rfl
@[simp] lemma lsum_cons (p : ℝ × ℝ) (P : List (ℝ × ℝ)) (s x : ℝ) :
    lsum (p :: P) s x = p.2 * exp ((p.1 - s) * x) + lsum P s x := rfl

/-- Coefficients after differentiating. -/
def dcoef (s : ℝ) (P : List (ℝ × ℝ)) : List (ℝ × ℝ) := P.map fun p => (p.1, p.2 * (p.1 - s))

lemma lsum_nil_fun (s : ℝ) : lsum [] s = fun _ => 0 := by funext; rfl

lemma lsum_cons_fun (p : ℝ × ℝ) (P : List (ℝ × ℝ)) (s : ℝ) :
    lsum (p :: P) s = fun y => p.2 * exp ((p.1 - s) * y) + lsum P s y := by funext; rfl

lemma hasDerivAt_lsum (P : List (ℝ × ℝ)) (s x : ℝ) :
    HasDerivAt (lsum P s) (lsum (dcoef s P) s x) x := by
  induction P with
  | nil => rw [lsum_nil_fun]; simpa [dcoef] using hasDerivAt_const x (0 : ℝ)
  | cons p P ih =>
    have h : HasDerivAt (fun y => p.2 * exp ((p.1 - s) * y))
        (p.2 * (exp ((p.1 - s) * x) * (p.1 - s))) x := by
      have := (((hasDerivAt_id x).const_mul (p.1 - s)).exp).const_mul p.2
      simpa using this
    rw [lsum_cons_fun]
    refine (h.add ih).congr_deriv ?_
    simp [dcoef, lsum_cons]; ring

lemma continuous_lsum (P : List (ℝ × ℝ)) (s : ℝ) : Continuous (lsum P s) := by
  induction P with
  | nil => rw [lsum_nil_fun]; exact continuous_const
  | cons p P ih => rw [lsum_cons_fun]; fun_prop

lemma lsum_shift (P : List (ℝ × ℝ)) (s t x : ℝ) :
    lsum P s x = exp ((t - s) * x) * lsum P t x := by
  induction P with
  | nil => simp
  | cons p P ih =>
    rw [lsum_cons, lsum_cons, ih, mul_add, ← mul_assoc, mul_comm (exp _) p.2, mul_assoc,
      ← exp_add]
    ring_nf

lemma lsum_shift_eq_zero_iff (P : List (ℝ × ℝ)) (s t x : ℝ) :
    lsum P s x = 0 ↔ lsum P t x = 0 := by
  rw [lsum_shift P s t x]; simp [(exp_pos _).ne']

/-- **Zero count for exponential sums with distinct exponents.** -/
theorem lsum_zeros_aux (n : ℕ) : ∀ (P : List (ℝ × ℝ)), P.length = n →
    ∀ (s : ℝ), (P.map Prod.fst).Nodup → (∃ p ∈ P, p.2 ≠ 0) →
      ∀ Z : Finset ℝ, (∀ z ∈ Z, lsum P s z = 0) → Z.card + 1 ≤ P.length := by
  induction n with
  | zero => intro P hP s _ ⟨p, hp, _⟩; simp [List.length_eq_zero_iff.mp hP] at hp
  | succ n ihn =>
  intro P' hlenP
  match P', hlenP with
  | p0 :: P, hlenP =>
    have ih : ∀ (Q : List (ℝ × ℝ)), Q.length = P.length →
        ∀ (s : ℝ), (Q.map Prod.fst).Nodup → (∃ p ∈ Q, p.2 ≠ 0) →
          ∀ Z : Finset ℝ, (∀ z ∈ Z, lsum Q s z = 0) → Z.card + 1 ≤ Q.length := by
      intro Q hQ; apply ihn; simp at hlenP; omega
    intro s hnd hc Z hZ
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hp0, hnd⟩ := hnd
    simp only [List.length_cons]
    by_cases hP : ∃ p ∈ P, p.2 ≠ 0
    · set P' := dcoef p0.1 P
      have hnd' : (P'.map Prod.fst).Nodup := by
        simpa [P', dcoef, List.map_map, Function.comp_def] using hnd
      have hc' : ∃ p ∈ P', p.2 ≠ 0 := by
        obtain ⟨p, hp, hcp⟩ := hP
        refine ⟨(p.1, p.2 * (p.1 - p0.1)), List.mem_map.mpr ⟨p, hp, rfl⟩,
          mul_ne_zero hcp (sub_ne_zero.mpr ?_)⟩
        rintro h; exact hp0 (h ▸ List.mem_map_of_mem hp)
      have hlen : P'.length = P.length := by simp [P', dcoef]
      have hfin : {x | lsum P' p0.1 x = 0}.Finite := by
        by_contra hinf
        obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf P.length
        have := ih P' hlen p0.1 hnd' hc' t (fun z hz => ht hz)
        omega
      have hderiv : ∀ x, deriv (lsum (p0 :: P) p0.1) x = lsum P' p0.1 x := by
        intro x
        rw [(hasDerivAt_lsum (p0 :: P) p0.1 x).deriv]
        simp [dcoef, P']
      have hZ' : ∀ z ∈ Z, lsum (p0 :: P) p0.1 z = 0 := fun z hz =>
        (lsum_shift_eq_zero_iff _ s p0.1 z).mp (hZ z hz)
      have key : Z.card ≤ hfin.toFinset.card + 1 := by
        refine Finset.card_le_of_interleaved fun x hx y hy hxy _ => ?_
        obtain ⟨z, hz, hz0⟩ := exists_deriv_eq_zero hxy
          (continuous_lsum _ p0.1).continuousOn ((hZ' x hx).trans (hZ' y hy).symm)
        refine ⟨z, ?_, hz.1, hz.2⟩
        rw [Set.Finite.mem_toFinset]
        show lsum P' p0.1 z = 0
        rw [← hderiv]; exact hz0
      have := ih P' hlen p0.1 hnd' hc' hfin.toFinset (fun z hz => by
        rw [Set.Finite.mem_toFinset] at hz; exact hz)
      omega
    · push Not at hP
      obtain ⟨p, hp, hcp⟩ := hc
      have hpe : p = p0 := by
        rcases List.mem_cons.mp hp with h | h
        · exact h
        · exact absurd (hP p h) hcp
      subst hpe
      have hzero : ∀ x, lsum P s x = 0 := by
        intro x
        unfold lsum
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
        rw [hP q hq, zero_mul]
      have hZe : Z = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        have h := hZ z hz
        rw [lsum_cons, hzero, add_zero] at h
        exact (mul_ne_zero hcp (exp_pos _).ne') h
      simp [hZe]

theorem lsum_zeros (P : List (ℝ × ℝ)) (s : ℝ) (hnd : (P.map Prod.fst).Nodup)
    (hc : ∃ p ∈ P, p.2 ≠ 0) (Z : Finset ℝ) (hZ : ∀ z ∈ Z, lsum P s z = 0) :
    Z.card + 1 ≤ P.length :=
  lsum_zeros_aux P.length P rfl s hnd hc Z hZ

/-! ### The segmented terminal pressure -/

/-- Total duration. -/
def total (l : List Seg) : ℝ := (l.map Seg.τ).sum

@[simp] lemma total_nil : total [] = 0 := rfl
@[simp] lemma total_cons (s : Seg) (l : List Seg) : total (s :: l) = s.τ + total l := by
  simp [total]

/-- Last input level (`x` if there are no segments). -/
def lastQ : ℝ → List Seg → ℝ
  | x, [] => x
  | _, s :: l => lastQ s.q l

/-- Exponent/coefficient pairs `(-R_j, q_j - q_{j+1})`, with `q_0 = x`. -/
def ppairs : ℝ → List Seg → List (ℝ × ℝ)
  | _, [] => []
  | x, s :: l => (-(s.τ + total l), x - s.q) :: ppairs s.q l

lemma lsum_ppairs_affine (k y z : ℝ) (l : List Seg) :
    lastQ y l + lsum (ppairs y l) 0 k
      = lastQ z l + lsum (ppairs z l) 0 k + (y - z) * exp (-(k * total l)) := by
  cases l with
  | nil => simp [lastQ, ppairs]
  | cons s l =>
    simp only [lastQ, ppairs, lsum_cons, total_cons]
    ring_nf

/-- **Telescoped terminal pressure** (equation (segmented-rate)). -/
theorem run_eq_ppairs (k : ℝ) (l : List Seg) :
    ∀ x, run k x l = lastQ x l + lsum (ppairs x l) 0 k := by
  induction l with
  | nil => intro x; simp [lastQ, ppairs]
  | cons s l ih =>
    intro x
    rw [run_cons, ih, lsum_ppairs_affine k _ s.q l]
    simp only [lastQ, ppairs, lsum_cons, flow]
    rw [show (-(s.τ + total l) - 0) * k = -(k * s.τ) + -(k * total l) by ring, exp_add]
    ring

lemma ppairs_fst_ge (l : List Seg) (hτ : ∀ s ∈ l, 0 ≤ s.τ) :
    ∀ x, ∀ p ∈ ppairs x l, -(total l) ≤ p.1 := by
  induction l with
  | nil => intro x p hp; simp [ppairs] at hp
  | cons s l ih =>
    intro x p hp
    have hs := hτ s List.mem_cons_self
    have hl : ∀ t ∈ l, 0 ≤ t.τ := fun t ht => hτ t (List.mem_cons_of_mem _ ht)
    simp only [ppairs, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp
    · have := ih hl s.q p hp; simp only [total_cons]; linarith

lemma ppairs_nodup (l : List Seg) (hτ : ∀ s ∈ l, 0 < s.τ) :
    ∀ x, ((ppairs x l).map Prod.fst).Nodup := by
  induction l with
  | nil => intro x; simp [ppairs]
  | cons s l ih =>
    intro x
    have hs := hτ s List.mem_cons_self
    have hl : ∀ t ∈ l, 0 < t.τ := fun t ht => hτ t (List.mem_cons_of_mem _ ht)
    simp only [ppairs, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl s.q⟩
    intro hmem
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
    have := ppairs_fst_ge l (fun t ht => (hl t ht).le) s.q p hp
    simp at hpe; linarith

lemma total_pos_of (l : List Seg) (hτ : ∀ s ∈ l, 0 < s.τ) : ∀ p ∈ ppairs x l, p.1 < 0 := by
  induction l generalizing x with
  | nil => intro p hp; simp [ppairs] at hp
  | cons s l ih =>
    intro p hp
    have hs := hτ s List.mem_cons_self
    have hl : ∀ t ∈ l, 0 < t.τ := fun t ht => hτ t (List.mem_cons_of_mem _ ht)
    have htot : 0 ≤ total l := by
      unfold total; exact List.sum_nonneg (by
        intro a ha; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha; exact (hl t ht).le)
    simp only [ppairs, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp; linarith
    · exact ih hl p hp

/-- **Corollary (finite critical rates), segmented form.** With positive durations, unless all
level jumps `q_j - q_{j+1}` (with `q_0 = p₀`) vanish, the rate derivative of the terminal pressure
of an `m`-segment input has at most `m - 1` zeros. -/
theorem segmented_critical_rates (l : List Seg) (p0 : ℝ) (hτ : ∀ s ∈ l, 0 < s.τ)
    (hjump : ∃ p ∈ ppairs p0 l, p.2 ≠ 0) (Z : Finset ℝ)
    (hZ : ∀ k ∈ Z, deriv (fun k => run k p0 l) k = 0) : Z.card + 1 ≤ l.length := by
  have hfun : (fun k => run k p0 l) = fun k => lastQ p0 l + lsum (ppairs p0 l) 0 k := by
    ext k; exact run_eq_ppairs k l p0
  have hd : ∀ k, deriv (fun k => run k p0 l) k = lsum (dcoef 0 (ppairs p0 l)) 0 k := by
    intro k
    rw [hfun]
    exact ((hasDerivAt_lsum _ 0 k).const_add _).deriv
  have hlen : (dcoef 0 (ppairs p0 l)).length = l.length := by
    simp only [dcoef, List.length_map]
    clear hjump hZ hd hfun
    induction l generalizing p0 with
    | nil => rfl
    | cons s l ih => simp [ppairs, ih s.q (fun t ht => hτ t (List.mem_cons_of_mem _ ht))]
  have hnd : ((dcoef 0 (ppairs p0 l)).map Prod.fst).Nodup := by
    simpa [dcoef, List.map_map, Function.comp_def] using ppairs_nodup l hτ p0
  have hc : ∃ p ∈ dcoef 0 (ppairs p0 l), p.2 ≠ 0 := by
    obtain ⟨p, hp, hcp⟩ := hjump
    refine ⟨(p.1, p.2 * (p.1 - 0)), List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
    have := total_pos_of l hτ p hp
    simp only [sub_zero]; exact mul_ne_zero hcp this.ne
  have := lsum_zeros _ 0 hnd hc Z (fun k hk => (hd k).symm ▸ hZ k hk)
  rwa [hlen] at this

end Marsh
