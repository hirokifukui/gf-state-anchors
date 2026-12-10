import Mathlib

/-!
# Marsh (arXiv:2510.17551v5), piecewise-constant core

One perfusion-limited compartment with rate `k` breathing a constant inspired inert
pressure `q` for a time `τ` moves its tension `x` by the affine flow
`flow k q τ x = q + (x - q) * exp (-(k τ))`.  A profile made of constant segments is a list
of `Seg`, and `run k x l` applies the segments in order.

This file transcribes the statements of the paper that live entirely on such profiles:
* Lemma 4.2 (terminal state ordering under swapped constant segments),
* Theorem 3.2 restricted to constant segments (gas-envelope dominance),
* Theorem 3.4, state part (zero inert hold consolidation),
* Theorem 4.4, discrete version (monotone rearrangement for endpoint objectives),
* Theorem 10.1, piecewise-constant version (saturation decompression endpoint principle),
* Proposition 10.3, closed form (terminal pressure after a two-level bounce).
-/

open Real

namespace Marsh

/-- Affine tissue flow over one constant segment. -/
noncomputable def flow (k q τ x : ℝ) : ℝ := q + (x - q) * exp (-(k * τ))

lemma flow_eq (k q τ x : ℝ) :
    flow k q τ x = q * (1 - exp (-(k * τ))) + x * exp (-(k * τ)) := by
  unfold flow; ring

lemma exp_neg_mul_le_one {k τ : ℝ} (hk : 0 ≤ k) (hτ : 0 ≤ τ) : exp (-(k * τ)) ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hk hτ))

/-- **Lemma 4.2** (swap identity). -/
theorem swap_identity (k qa τa qb τb x : ℝ) :
    flow k qb τb (flow k qa τa x) - flow k qa τa (flow k qb τb x)
      = (1 - exp (-(k * τa))) * (1 - exp (-(k * τb))) * (qb - qa) := by
  unfold flow; ring

/-- **Lemma 4.2** (order): executing the lower input first leaves at least as much gas. -/
theorem swap_le {k qa τa qb τb : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ τa) (hb : 0 ≤ τb)
    (hq : qa ≤ qb) (x : ℝ) :
    flow k qa τa (flow k qb τb x) ≤ flow k qb τb (flow k qa τa x) := by
  have h := swap_identity k qa τa qb τb x
  have h1 : 0 ≤ 1 - exp (-(k * τa)) := sub_nonneg.2 (exp_neg_mul_le_one hk ha)
  have h2 : 0 ≤ 1 - exp (-(k * τb)) := sub_nonneg.2 (exp_neg_mul_le_one hk hb)
  have h3 : 0 ≤ qb - qa := sub_nonneg.2 hq
  have : 0 ≤ (1 - exp (-(k * τa))) * (1 - exp (-(k * τb))) * (qb - qa) :=
    mul_nonneg (mul_nonneg h1 h2) h3
  linarith

lemma flow_mono_x (k q τ : ℝ) {x y : ℝ} (h : x ≤ y) : flow k q τ x ≤ flow k q τ y := by
  unfold flow
  have := exp_pos (-(k * τ))
  nlinarith

lemma flow_mono_q {k τ : ℝ} (hk : 0 ≤ k) (hτ : 0 ≤ τ) {q q' : ℝ} (h : q ≤ q') (x : ℝ) :
    flow k q τ x ≤ flow k q' τ x := by
  rw [flow_eq, flow_eq]
  have := exp_neg_mul_le_one hk hτ
  nlinarith

/-- The flow is a contraction with factor `exp (-(k τ))`. -/
lemma flow_sub (k q τ x y : ℝ) : flow k q τ x - flow k q τ y = (x - y) * exp (-(k * τ)) := by
  unfold flow; ring

lemma abs_flow_sub_le {k τ : ℝ} (hk : 0 ≤ k) (hτ : 0 ≤ τ) (q x y : ℝ) :
    |flow k q τ x - flow k q τ y| ≤ |x - y| := by
  rw [flow_sub, abs_mul, abs_of_pos (exp_pos _)]
  have h1 := exp_neg_mul_le_one hk hτ
  have h2 := abs_nonneg (x - y)
  nlinarith

/-- A constant segment: inspired inert pressure `q`, duration `τ`. -/
structure Seg where
  q : ℝ
  τ : ℝ

/-- Apply a list of constant segments in order. -/
noncomputable def run (k : ℝ) : ℝ → List Seg → ℝ
  | x, [] => x
  | x, s :: l => run k (flow k s.q s.τ x) l

@[simp] lemma run_nil (k x : ℝ) : run k x [] = x := rfl
@[simp] lemma run_cons (k x : ℝ) (s : Seg) (l : List Seg) :
    run k x (s :: l) = run k (flow k s.q s.τ x) l := rfl

lemma run_append (k x : ℝ) (l m : List Seg) : run k x (l ++ m) = run k (run k x l) m := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih => simp [ih]

lemma run_mono_x (k : ℝ) (l : List Seg) {x y : ℝ} (h : x ≤ y) : run k x l ≤ run k y l := by
  induction l generalizing x y with
  | nil => simpa using h
  | cons s l ih => exact ih (flow_mono_x k s.q s.τ h)

/-! ### Theorem 3.2 (gas-envelope dominance), constant-segment form -/

/-- Same durations, pointwise no larger inputs. -/
def Dominated (l l' : List Seg) : Prop :=
  List.Forall₂ (fun s s' : Seg => s.τ = s'.τ ∧ s.q ≤ s'.q ∧ 0 ≤ s.τ) l l'

/-- **Theorem 3.2** on constant segments: a pointwise lower inspired inert pressure, from a
no larger initial state, gives a no larger tension at every segment end. -/
theorem gas_envelope {k : ℝ} (hk : 0 ≤ k) {l l' : List Seg} (h : Dominated l l')
    {x x' : ℝ} (hx : x ≤ x') : run k x l ≤ run k x' l' := by
  induction h generalizing x x' with
  | nil => simpa using hx
  | @cons s s' l l' hs _ ih =>
    obtain ⟨hτ, hq, hτ0⟩ := hs
    simp only [run_cons]
    apply ih
    calc flow k s.q s.τ x ≤ flow k s.q s.τ x' := flow_mono_x _ _ _ hx
      _ ≤ flow k s'.q s.τ x' := flow_mono_q hk hτ0 hq x'
      _ = flow k s'.q s'.τ x' := by rw [hτ]

/-! ### Theorem 3.4 (zero inert hold consolidation), state part -/

/-- On a zero inert gas the exit state depends only on the total elapsed time. -/
theorem run_zero_inert (k x : ℝ) (l : List Seg) (h0 : ∀ s ∈ l, s.q = 0) :
    run k x l = x * exp (-(k * (l.map Seg.τ).sum)) := by
  induction l generalizing x with
  | nil => simp
  | cons s l ih =>
    have hs : s.q = 0 := h0 s (by simp)
    have hl : ∀ t ∈ l, t.q = 0 := fun t ht => h0 t (by simp [ht])
    simp only [run_cons, ih _ hl, flow, hs, List.map_cons, List.sum_cons]
    rw [show -(k * (s.τ + (l.map Seg.τ).sum)) = -(k * s.τ) + -(k * (l.map Seg.τ).sum) by ring,
      exp_add]
    ring

/-- Consolidation: any two zero inert subprofiles of equal total duration have the same exit
state. -/
theorem zero_inert_same_exit (k x : ℝ) (l m : List Seg) (hl : ∀ s ∈ l, s.q = 0)
    (hm : ∀ s ∈ m, s.q = 0) (hT : (l.map Seg.τ).sum = (m.map Seg.τ).sum) :
    run k x l = run k x m := by
  rw [run_zero_inert k x l hl, run_zero_inert k x m hm, hT]

/-- The normalised oversaturation `(P - M)_+ / M` is nonincreasing in the ceiling. -/
lemma oversat_anti_ceiling {P M M' : ℝ} (hP : 0 ≤ P) (hM : 0 < M) (hMM : M ≤ M') :
    max 0 ((P - M') / M') ≤ max 0 ((P - M) / M) := by
  apply max_le_max le_rfl
  have hM' : 0 < M' := lt_of_lt_of_le hM hMM
  rw [sub_div, sub_div, div_self hM.ne', div_self hM'.ne']
  have : P / M' ≤ P / M := div_le_div_of_nonneg_left hP hM hMM
  linarith

/-! ### Theorem 4.4, discrete form: descending inputs minimise the terminal state -/

/-- `a` may precede `b` in the descending order. -/
def desc (a b : Seg) : Prop := b.q ≤ a.q

noncomputable instance : DecidableRel desc := fun _ _ => Classical.dec _

lemma run_orderedInsert_le {k : ℝ} (hk : 0 ≤ k) (a : Seg) (ha : 0 ≤ a.τ) :
    ∀ (s : List Seg), (∀ t ∈ s, 0 ≤ t.τ) → ∀ x,
      run k x (s.orderedInsert desc a) ≤ run k x (a :: s)
  | [], _, x => le_rfl
  | b :: t, hs, x => by
    have hb : 0 ≤ b.τ := hs b (by simp)
    have ht : ∀ u ∈ t, 0 ≤ u.τ := fun u hu => hs u (by simp [hu])
    by_cases hab : desc a b
    · simp [List.orderedInsert, hab]
    · have hlt : a.q ≤ b.q := le_of_lt (lt_of_not_ge hab)
      simp only [List.orderedInsert, hab, if_false, run_cons]
      calc run k (flow k b.q b.τ x) (t.orderedInsert desc a)
          ≤ run k (flow k b.q b.τ x) (a :: t) := run_orderedInsert_le hk a ha t ht _
        _ = run k (flow k a.q a.τ (flow k b.q b.τ x)) t := rfl
        _ ≤ run k (flow k b.q b.τ (flow k a.q a.τ x)) t :=
            run_mono_x k t (swap_le hk ha hb hlt x)

/-- **Theorem 4.4** (discrete): sorting the constant segments by nonincreasing inspired
inert pressure never increases the terminal tension, for every compartment rate `k ≥ 0`. -/
theorem run_insertionSort_le {k : ℝ} (hk : 0 ≤ k) :
    ∀ (l : List Seg), (∀ t ∈ l, 0 ≤ t.τ) → ∀ x, run k x (l.insertionSort desc) ≤ run k x l
  | [], _, x => le_rfl
  | a :: l, hl, x => by
    have ha : 0 ≤ a.τ := hl a (by simp)
    have hl' : ∀ t ∈ l, 0 ≤ t.τ := fun t ht => hl t (by simp [ht])
    have hsort : ∀ t ∈ l.insertionSort desc, 0 ≤ t.τ := fun t ht =>
      hl' t ((List.perm_insertionSort desc l).mem_iff.1 ht)
    calc run k x ((l.insertionSort desc).orderedInsert desc a)
        ≤ run k x (a :: l.insertionSort desc) := run_orderedInsert_le hk a ha _ hsort x
      _ = run k (flow k a.q a.τ x) (l.insertionSort desc) := rfl
      _ ≤ run k (flow k a.q a.τ x) l := run_insertionSort_le hk l hl' _

/-! ### Theorem 10.1 (saturation endpoint principle), constant-segment form -/

/-- Inspired inputs nonincreasing along the profile. -/
def NonincInputs (l : List Seg) : Prop := List.IsChain (fun a b : Seg => b.q ≤ a.q) l

/-- Slower compartments retain more gas when every input is at or below the current tension
and inputs never increase. -/
theorem run_anti_rate {k k' : ℝ} (hk : 0 ≤ k) (hkk : k ≤ k') :
    ∀ (l : List Seg), (∀ t ∈ l, 0 ≤ t.τ) → NonincInputs l →
      ∀ {x x' : ℝ}, x' ≤ x → (∀ s ∈ l.head?, s.q ≤ x') → run k' x' l ≤ run k x l
  | [], _, _, x, x', hxx, _ => by simpa using hxx
  | s :: l, hτ, hch, x, x', hxx, hhead => by
    have hs : 0 ≤ s.τ := hτ s (by simp)
    have hl : ∀ t ∈ l, 0 ≤ t.τ := fun t ht => hτ t (by simp [ht])
    have hq : s.q ≤ x' := hhead s (by simp)
    simp only [run_cons]
    have he : exp (-(k' * s.τ)) ≤ exp (-(k * s.τ)) :=
      exp_le_exp.2 (by nlinarith)
    have he0 : 0 < exp (-(k' * s.τ)) := exp_pos _
    have step : flow k' s.q s.τ x' ≤ flow k s.q s.τ x := by
      unfold flow
      have h1 : 0 ≤ x' - s.q := sub_nonneg.2 hq
      have h2 : x' - s.q ≤ x - s.q := by linarith
      nlinarith [mul_le_mul h2 he he0.le (by linarith)]
    have hstay : s.q ≤ flow k' s.q s.τ x' := by
      unfold flow
      have h1 : 0 ≤ x' - s.q := sub_nonneg.2 hq
      nlinarith
    have hch' : NonincInputs l := hch.tail
    apply run_anti_rate hk hkk l hl hch' step
    intro t ht
    cases l with
    | nil => simp at ht
    | cons u l =>
      simp at ht
      subst ht
      have : u.q ≤ s.q := hch.rel_head
      linarith

/-- **Theorem 10.1** (constant segments): with initial tension at or above the first upper
input and nonincreasing upper inputs, the worst case is the simultaneous endpoint
(upper initial state, upper inputs, lower rate). -/
theorem saturation_endpoint {k kLow : ℝ} (hk0 : 0 ≤ kLow) (hk : kLow ≤ k)
    {l lUp : List Seg} (hdom : Dominated l lUp) (hτ : ∀ t ∈ lUp, 0 ≤ t.τ)
    (hdec : NonincInputs lUp) {P0 P0Up : ℝ} (hP : P0 ≤ P0Up)
    (hsat : ∀ s ∈ lUp.head?, s.q ≤ P0Up) :
    run k P0 l ≤ run kLow P0Up lUp :=
  le_trans (gas_envelope (le_trans hk0 hk) hdom hP)
    (run_anti_rate hk0 hk lUp hτ hdec le_rfl hsat)

/-! ### Proposition 10.3: two-level bounce, closed form -/

/-- **Proposition 10.3**, equation (bounce-terminal). -/
theorem bounce_terminal (k qb tb qs ta p0 : ℝ) :
    run k p0 [⟨qb, tb⟩, ⟨qs, ta⟩]
      = qs + (qb - qs) * exp (-(k * ta)) + (p0 - qb) * exp (-(k * (ta + tb))) := by
  simp only [run_cons, run_nil, flow]
  rw [show -(k * (ta + tb)) = -(k * ta) + -(k * tb) by ring, exp_add]
  ring

end Marsh
