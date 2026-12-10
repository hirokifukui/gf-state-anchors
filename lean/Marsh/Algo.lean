import Marsh.Flow

/-!
# Marsh (arXiv:2510.17551v5), algorithmic and frontier statements

* Theorem 5.1, obstruction part (clipped oversaturation is not a sufficient state),
* Theorem 5.2 (one-sided enclosure certificate),
* Theorem 5.5, arithmetic of the Subset Sum gadget,
* Theorem 6.2 on a finite outcome set (frontier conjugacy, weak and strong duality,
  lottery attaining the convexified frontier).
-/

open Real

namespace Marsh

/-! ### Theorem 5.1: two zero-load labels with different successors -/

/-- **Theorem 5.1** (obstruction).  If a hold has inspired inert pressure above the ceiling,
there are two incoming tensions below the ceiling (both with clipped load zero) and a common
positive dwell after which one is below and the other above the ceiling. -/
theorem state_obstruction {k q M : ℝ} (hk : 0 < k) (hM : 0 < M) (hqM : M < q) :
    ∃ τ > 0, ∃ Pm Pp : ℝ, 0 ≤ Pm ∧ Pm < Pp ∧ Pp < M ∧
      flow k q τ Pm < M ∧ M < flow k q τ Pp := by
  have hq : 0 < q := lt_trans hM hqM
  set c : ℝ := ((q - M) / q + 1) / 2 with hc
  have hr0 : 0 < (q - M) / q := div_pos (by linarith) hq
  have hr1 : (q - M) / q < 1 := by rw [div_lt_one hq]; linarith
  have hc0 : 0 < c := by linarith
  have hc1 : c < 1 := by linarith
  have hcr : q - M < q * c := by
    have : (q - M) / q < c := by linarith
    rwa [div_lt_iff₀ hq, mul_comm] at this
  have hτ : 0 < -(log c) / k := div_pos (neg_pos.2 (log_neg hc0 hc1)) hk
  have he : exp (-(k * (-(log c) / k))) = c := by
    rw [show -(k * (-(log c) / k)) = log c by field_simp]
    exact exp_log hc0
  -- L = q - (q - M)/c is the threshold; take Pp halfway between L and M.
  set L : ℝ := q - (q - M) / c with hL
  have hLc : L * c = q * c - (q - M) := by
    rw [hL, sub_mul, div_mul_cancel₀ _ hc0.ne']
  have hL0 : 0 < L := by
    by_contra h; push Not at h; nlinarith
  have hLM : L < M := by
    by_contra h; push Not at h; nlinarith
  refine ⟨-(log c) / k, hτ, 0, (L + M) / 2, le_rfl, by linarith, by linarith, ?_, ?_⟩
  · unfold flow; rw [he]; nlinarith
  · unfold flow; rw [he]; nlinarith

/-! ### Theorem 5.2: one-sided enclosure certificate -/

section Enclosure

variable {α : Type*} [Preorder α]

/-- Exact replay of a fixed action sequence. -/
def exactSeq (F : ℕ → α → α) (P0 : α) : ℕ → α
  | 0 => P0
  | j + 1 => F j (exactSeq F P0 j)

/-- Replay with upward projection after every step. -/
def encSeq (F Q : ℕ → α → α) (P0 : α) : ℕ → α
  | 0 => Q 0 P0
  | j + 1 => Q (j + 1) (F j (encSeq F Q P0 j))

/-- **Theorem 5.2** (states). -/
theorem enclosure_state (F Q : ℕ → α → α) (hF : ∀ j, Monotone (F j))
    (hQ : ∀ j x, x ≤ Q j x) (P0 : α) : ∀ j, exactSeq F P0 j ≤ encSeq F Q P0 j
  | 0 => hQ 0 P0
  | j + 1 => le_trans (hF j (enclosure_state F Q hF hQ P0 j)) (hQ (j + 1) _)

/-- **Theorem 5.2** (risk): upward rounded risk of the enclosure bounds the exact risk, so
`R̂ ≤ ρ` certifies the unrounded cap. -/
theorem enclosure_risk (F Q : ℕ → α → α) (hF : ∀ j, Monotone (F j))
    (hQ : ∀ j x, x ≤ Q j x) (r : ℕ → α → ℝ) (hr : ∀ j, Monotone (r j))
    (Ψ : α → ℝ) (hΨ : Monotone Ψ) (U : ℝ → ℝ) (hU : ∀ x, x ≤ U x) (P0 : α) (m : ℕ) :
    (∑ j ∈ Finset.range m, r j (exactSeq F P0 j)) + Ψ (exactSeq F P0 m)
      ≤ (∑ j ∈ Finset.range m, U (r j (encSeq F Q P0 j))) + U (Ψ (encSeq F Q P0 m)) := by
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j _
    exact le_trans (hr j (enclosure_state F Q hF hQ P0 j)) (hU _)
  · exact le_trans (hΨ (enclosure_state F Q hF hQ P0 m)) (hU _)

end Enclosure

/-- The risk rounding `U_Δ(x) = Δ ⌈x/Δ⌉` never understates. -/
lemma le_ceil_round {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) : x ≤ Δ * ⌈x / Δ⌉ := by
  have h := Int.le_ceil (x / Δ)
  rw [div_le_iff₀ hΔ] at h
  linarith [mul_comm Δ (⌈x / Δ⌉ : ℝ)]

/-! ### Theorem 5.5: the Subset Sum gadget -/

/-- **Theorem 5.5**, arithmetic core.  With pure oxygen, half-time 1, unit transit and the
selected dwells summing to `W/B`, the schedule meets `T ≤ 2` and `Ψ = 2^{-T} ≤ 1/4`
exactly when `W = B`. -/
theorem hardness_gadget {B W : ℝ} (hB : 0 < B) :
    (1 + W / B ≤ 2 ∧ exp (-(log 2) * (1 + W / B)) ≤ 1 / 4) ↔ W = B := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have e2 : exp (2 * log 2) = 4 := by
    rw [two_mul, exp_add, exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have e4 : exp (-(2 * log 2)) = 1 / 4 := by rw [exp_neg, e2]; norm_num
  constructor
  · rintro ⟨h1, h2⟩
    rw [← e4, exp_le_exp] at h2
    have hWB1 : W / B ≤ 1 := by linarith
    have hWB2 : 1 ≤ W / B := by
      by_contra hc
      push Not at hc
      nlinarith [mul_lt_mul_of_pos_left (show 1 + W / B < 2 by linarith) hl]
    have h : W / B = 1 := le_antisymm hWB1 hWB2
    rw [div_eq_one_iff_eq hB.ne'] at h
    exact h
  · intro h
    subst h
    rw [div_self hB.ne']
    refine ⟨by norm_num, ?_⟩
    rw [← e4]
    apply le_of_eq
    congr 1
    ring

/-- Dwells `w_j / B` on top of a unit transit give total time `1 + W/B` and, on pure oxygen
with rate `log 2`, terminal tension `exp (-(log 2) (1 + W/B))` from `P⁰ = 1`. -/
theorem hardness_schedule (B : ℝ) (A : List ℝ) :
    run (log 2) 1 (⟨0, 1⟩ :: A.map (fun w => (⟨0, w / B⟩ : Seg)))
      = exp (-(log 2) * (1 + (A.map (fun w => w / B)).sum)) := by
  rw [run_zero_inert]
  · simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, one_mul]
    congr 1; ring
  · intro s hs
    simp only [List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨w, _, rfl⟩ <;> rfl

/-! ### Theorem 6.2 on a finite outcome set -/

section Frontier

variable (S : Finset (ℝ × ℝ)) (hS : S.Nonempty)

/-- Scalarised value `J(λ) = min (T + λ R)`. -/
noncomputable def Jval (lam : ℝ) : ℝ := S.inf' hS (fun p => p.1 + lam * p.2)

/-- Weak duality: `J(λ) - λρ ≤ T` for every cap-feasible outcome. -/
theorem weak_duality {lam ρ : ℝ} (hlam : 0 ≤ lam) {p : ℝ × ℝ} (hp : p ∈ S)
    (hpr : p.2 ≤ ρ) : Jval S hS lam - lam * ρ ≤ p.1 := by
  have h1 : Jval S hS lam ≤ p.1 + lam * p.2 := Finset.inf'_le _ hp
  nlinarith [mul_le_mul_of_nonneg_left hpr hlam]

/-- **Theorem 6.2**, conjugacy (6.1): `J(λ) = inf_ρ (C(ρ) + λ ρ)`, the infimum being attained
at the risk of a scalar optimum by a capped optimum. -/
theorem conjugacy_attained (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ p ∈ S, (∀ p' ∈ S, p'.2 ≤ p.2 → p.1 ≤ p'.1) ∧ Jval S hS lam = p.1 + lam * p.2 := by
  obtain ⟨p0, hp0, hJ⟩ := Finset.exists_mem_eq_inf' hS (fun p : ℝ × ℝ => p.1 + lam * p.2)
  have hF : (S.filter (fun p' : ℝ × ℝ => p'.2 ≤ p0.2)).Nonempty :=
    ⟨p0, Finset.mem_filter.2 ⟨hp0, le_rfl⟩⟩
  obtain ⟨p, hpF, hpmin⟩ := Finset.exists_min_image _ (fun p' : ℝ × ℝ => p'.1) hF
  have hpS : p ∈ S := (Finset.mem_filter.1 hpF).1
  have hpr : p.2 ≤ p0.2 := (Finset.mem_filter.1 hpF).2
  refine ⟨p, hpS, fun p' hp' hle => hpmin p' (Finset.mem_filter.2 ⟨hp', le_trans hle hpr⟩), ?_⟩
  have h1 : Jval S hS lam ≤ p.1 + lam * p.2 := Finset.inf'_le _ hpS
  have h2 : p.1 ≤ p0.1 := hpmin p0 (Finset.mem_filter.2 ⟨hp0, le_rfl⟩)
  have h3 : lam * p.2 ≤ lam * p0.2 := mul_le_mul_of_nonneg_left hpr hlam
  have h4 : Jval S hS lam = p0.1 + lam * p0.2 := hJ
  linarith

/-- Every capped value dominates `inf_ρ (C ρ + λ ρ)`: for a cap-feasible `p`,
`J(λ) ≤ T(p) + λ ρ`. -/
theorem conjugacy_le {lam ρ : ℝ} (hlam : 0 ≤ lam) {p : ℝ × ℝ} (hp : p ∈ S) (hpr : p.2 ≤ ρ) :
    Jval S hS lam ≤ p.1 + lam * ρ := by
  have := weak_duality S hS hlam hp hpr; linarith

/-- **Theorem 6.2(c)**: the dual value at `λ` equals the time of a cap-feasible outcome
exactly when that outcome is scalar optimal at `λ` and complementary slackness holds. -/
theorem strong_duality_iff {lam ρ : ℝ} (hlam : 0 ≤ lam) {p : ℝ × ℝ} (hp : p ∈ S)
    (hpr : p.2 ≤ ρ) :
    Jval S hS lam - lam * ρ = p.1 ↔
      (Jval S hS lam = p.1 + lam * p.2 ∧ lam * (p.2 - ρ) = 0) := by
  have h1 : Jval S hS lam ≤ p.1 + lam * p.2 := Finset.inf'_le _ hp
  have h3 : lam * p.2 ≤ lam * ρ := mul_le_mul_of_nonneg_left hpr hlam
  constructor
  · intro h
    refine ⟨by linarith, ?_⟩
    nlinarith
  · rintro ⟨h1', h2'⟩
    nlinarith

/-- When strong duality holds at `λ`, the cap-feasible outcome is a capped optimum. -/
theorem capped_optimal_of_dual {lam ρ : ℝ} (hlam : 0 ≤ lam) {p : ℝ × ℝ}
    (hd : Jval S hS lam - lam * ρ = p.1) {p' : ℝ × ℝ} (hp' : p' ∈ S) (hp'r : p'.2 ≤ ρ) :
    p.1 ≤ p'.1 := by
  have := weak_duality S hS hlam hp' hp'r; linarith

end Frontier

/-- **Theorem 6.2(d)**: a lottery over two scalar optima on the same supporting line attains
expected risk `ρ` and expected time `J(λ) - λ ρ`. -/
theorem lottery {lam ρ Tm Rm Tp Rp J : ℝ} (hm : Tm + lam * Rm = J) (hp : Tp + lam * Rp = J)
    (hR : Rm < Rp) :
    let θ := (Rp - ρ) / (Rp - Rm)
    θ * Rm + (1 - θ) * Rp = ρ ∧ θ * Tm + (1 - θ) * Tp = J - lam * ρ := by
  intro θ
  have hd : Rp - Rm ≠ 0 := by linarith
  have hθ : θ * (Rp - Rm) = Rp - ρ := div_mul_cancel₀ _ hd
  constructor
  · linear_combination (-1 : ℝ) * hθ
  · have hTm : Tm = J - lam * Rm := by linarith
    have hTp : Tp = J - lam * Rp := by linarith
    rw [hTm, hTp]
    linear_combination lam * hθ

lemma lottery_weight {ρ Rm Rp : ℝ} (hR : Rm < Rp) (h1 : Rm ≤ ρ) (h2 : ρ ≤ Rp) :
    0 ≤ (Rp - ρ) / (Rp - Rm) ∧ (Rp - ρ) / (Rp - Rm) ≤ 1 := by
  have hd : 0 < Rp - Rm := by linarith
  constructor
  · exact div_nonneg (by linarith) hd.le
  · rw [div_le_one hd]; linarith

end Marsh
