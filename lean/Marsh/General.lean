import Marsh.FineZHL

/-!
# The fixed-anchor planner in general form

* Comparison schedules may also descend (one level per step).
* Any number of compartments with any positive rates, coefficients `a ≥ 0`, `0 < b ≤ 1`.
* Surface pressure `P0 > 0` and `ρ ≥ 0` bar per metre (altitude, fresh or salt water).
* Inspired inert pressure `qi z` any monotone function of depth (a gas plan by depth: air,
  nitrox, switches to leaner gases shallower).
* Levels `h > 0` apart; level `j` is governed by an arbitrary stop depth `stop j ≥ 0`
  (stop spacing, last stop at 3 m or 6 m).
* Bottom phases compared pointwise in depth, and lengthened only where every compartment is
  still loading.
-/

open Real

namespace Marsh.Finite

variable {S : Type*} [Preorder S]

/-- A model that also has one-level descents `Δ j` (from level `j` to `j + 1`). -/
structure ModelD (S : Type*) [Preorder S] extends Model S where
  Δ : ℕ → S → S
  Φ_le_Δ : ∀ j x, Φ j x ≤ Δ j x

/-- A feasible schedule of holds, one-level ascents and one-level descents. -/
structure SchedD (M : ModelD S) where
  j : ℕ → ℕ
  y : ℕ → S
  move : ∀ t, (j (t + 1) = j t ∧ y (t + 1) = M.Φ (j t) (y t)) ∨
              (0 < j t ∧ j (t + 1) = j t - 1 ∧ y (t + 1) = M.Ψ (j t) (y t)) ∨
              (j (t + 1) = j t + 1 ∧ y (t + 1) = M.Δ (j t) (y t))
  feas : ∀ t, M.F (j t) (y t)

/-- **Dominance over schedules that may also descend.** -/
theorem dominatesD (M : ModelD S) (p0 : ℕ × S) (h0 : M.F p0.1 p0.2) (σ : SchedD M)
    (hj0 : p0.1 ≤ σ.j 0) (hx0 : p0.2 ≤ σ.y 0) :
    ∀ t, (traj M.toModel p0 t).1 ≤ σ.j t ∧ (traj M.toModel p0 t).2 ≤ σ.y t ∧
      M.F (traj M.toModel p0 t).1 (traj M.toModel p0 t).2 := by
  intro t
  induction t with
  | zero => exact ⟨hj0, hx0, h0⟩
  | succ t ih =>
    obtain ⟨hj, hx, hf⟩ := ih
    rw [show traj M.toModel p0 (t + 1) = step M.toModel (traj M.toModel p0 t) from rfl]
    set g := (traj M.toModel p0 t).1; set x := (traj M.toModel p0 t).2
    refine ⟨?_, ?_, step_feas M.toModel hf⟩
    · rcases σ.move t with ⟨hjm, hym⟩ | ⟨hpos, hjm, hym⟩ | ⟨hjm, hym⟩
      · unfold step; split_ifs <;> simp only <;> omega
      · rcases lt_or_eq_of_le hj with hlt | heq
        · unfold step; split_ifs <;> simp only <;> omega
        · have hfeas : M.F (g - 1) (M.Ψ g x) := by
            have := σ.feas (t + 1); rw [hjm, hym, ← heq] at this
            exact M.F_down _ _ _ (M.Ψ_mono _ hx) this
          have hg : 0 < g := heq ▸ hpos
          unfold step; rw [if_pos ⟨hg, hfeas⟩]; simp only; omega
      · unfold step; split_ifs <;> simp only <;> omega
    · rcases σ.move t with ⟨hjm, hym⟩ | ⟨hpos, hjm, hym⟩ | ⟨hjm, hym⟩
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
      · rw [hym]; unfold step; split_ifs
        · exact (M.Ψ_le_Φ _ _).trans ((M.Φ_level _ _ _ hj).trans
            ((M.Φ_mono _ hx).trans (M.Φ_le_Δ _ _)))
        · exact (M.Φ_level _ _ _ hj).trans ((M.Φ_mono _ hx).trans (M.Φ_le_Δ _ _))

end Marsh.Finite

namespace Marsh.Gen

open Marsh.P16 (ramp ramp_mono ramp_le_flow flow_le_ramp flow_mono_q' flow_mono_x' flow_le_of)

/-- Descending exposes to higher pressures than holding at the start depth. -/
lemma flow_le_ramp_up {k qa qb dt x : ℝ} (hk : 0 < k) (hdt : 0 < dt) (hq : qa ≤ qb) :
    flow k qa dt x ≤ ramp k qa qb dt x := by
  unfold ramp flow
  have hu := add_one_le_exp (-(k * dt))
  have e : qa + (qb - qa) / dt * (dt - 1 / k) - (qa - x - (qb - qa) / dt / k) * exp (-(k * dt))
      - (qa + (x - qa) * exp (-(k * dt)))
      = (qb - qa) / dt * (dt - (1 - exp (-(k * dt))) / k) := by field_simp; ring
  have hR : 0 ≤ (qb - qa) / dt := div_nonneg (by linarith) hdt.le
  have hD : 0 ≤ dt - (1 - exp (-(k * dt))) / k := by
    rw [sub_nonneg, div_le_iff₀ hk]; nlinarith
  nlinarith [mul_nonneg hR hD]

/-- Physical and model parameters of a Bühlmann-type planner. -/
structure Params (n : ℕ) where
  k : Fin n → ℝ
  a : Fin n → ℝ
  b : Fin n → ℝ
  P0 : ℝ
  ρ : ℝ
  qi : ℝ → ℝ
  h : ℝ
  stop : ℕ → ℝ
  k_pos : ∀ i, 0 < k i
  a_nonneg : ∀ i, 0 ≤ a i
  b_pos : ∀ i, 0 < b i
  b_le_one : ∀ i, b i ≤ 1
  P0_pos : 0 < P0
  ρ_nonneg : 0 ≤ ρ
  h_pos : 0 < h
  qi_mono : Monotone qi
  stop_nonneg : ∀ j, 0 ≤ stop j

variable {n : ℕ} (p : Params n)

/-- Ambient pressure. -/
def Pa (z : ℝ) : ℝ := p.P0 + p.ρ * z

/-- Tolerated pressure with gradient factor `g`. -/
noncomputable def tol (i : Fin n) (z g : ℝ) : ℝ := Pa p z + g * (p.a i + Pa p z / p.b i - Pa p z)

lemma Pa_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ Pa p z := by
  unfold Pa; have := p.P0_pos; have := p.ρ_nonneg; positivity

lemma tol_gf_mono (i : Fin n) {z g g' : ℝ} (hz : 0 ≤ z) (hg : g ≤ g') : tol p i z g ≤ tol p i z g' := by
  unfold tol
  have hb := p.b_pos i; have hb1 := p.b_le_one i; have ha := p.a_nonneg i
  have hP := Pa_nonneg p hz
  have : Pa p z ≤ Pa p z / p.b i := by rw [le_div_iff₀ hb]; nlinarith
  nlinarith

/-- Holding at a level never violates that level's ceiling (the only link between the gas plan,
the stop map and the GF schedule that the theorems need). -/
def HoldSafe (gf : ℝ → ℝ) : Prop := ∀ (j : ℕ) (i : Fin n), p.qi (p.h * j) ≤ tol p i (p.stop j) (gf (p.stop j))

lemma holdSafe_mono {gf gf' : ℝ → ℝ} (hs : HoldSafe p gf) (hle : ∀ s, gf s ≤ gf' s) :
    HoldSafe p gf' := fun j i => (hs j i).trans (tol_gf_mono p i (p.stop_nonneg j) (hle _))

/-- The general staged planner with a GF schedule fixed in advance. -/
noncomputable def model (dt : ℝ) (hdt : 0 < dt) (gf : ℝ → ℝ) (hs : HoldSafe p gf) :
    Finite.ModelD (Fin n → ℝ) where
  Φ j x i := flow (p.k i) (p.qi (p.h * j)) dt (x i)
  Ψ j x i := ramp (p.k i) (p.qi (p.h * j)) (p.qi (p.h * j - p.h)) dt (x i)
  F j x := ∀ i, x i ≤ tol p i (p.stop j) (gf (p.stop j))
  Φ_mono j x y hxy i := flow_mono_x' (hxy i)
  Ψ_mono j x y hxy i := ramp_mono (hxy i)
  Ψ_le_Φ j x i := ramp_le_flow (p.k_pos i) hdt (p.qi_mono (by linarith [p.h_pos]))
  Φ_level j j' x hjj i := flow_mono_q' (p.k_pos i).le hdt.le (p.qi_mono (by
    have : (j : ℝ) ≤ j' := by exact_mod_cast hjj
    nlinarith [p.h_pos]))
  Φ_le_Ψ j j' x hjj i := by
    have h1 : p.h * j ≤ p.h * j' - p.h := by
      have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hjj
      nlinarith [p.h_pos]
    exact (flow_mono_q' (p.k_pos i).le hdt.le (p.qi_mono h1)).trans
      (flow_le_ramp (p.k_pos i) hdt (p.qi_mono (by linarith [p.h_pos])))
  F_down j x y hxy hy i := (hxy i).trans (hy i)
  F_stay j x hx i := flow_le_of (p.k_pos i).le hdt.le (hx i) (hs j i)
  Δ j x i := ramp (p.k i) (p.qi (p.h * j)) (p.qi (p.h * j + p.h)) dt (x i)
  Φ_le_Δ j x i := flow_le_ramp_up (p.k_pos i) hdt (p.qi_mono (by linarith [p.h_pos]))

/-- **General planner: no schedule of holds, ascents and descents surfaces earlier.** -/
theorem gen_dominates (dt : ℝ) (hdt : 0 < dt) (gf : ℝ → ℝ) (hs : HoldSafe p gf)
    (p0 : ℕ × (Fin n → ℝ)) (h0 : (model p dt hdt gf hs).F p0.1 p0.2)
    (σ : Finite.SchedD (model p dt hdt gf hs)) (hj : p0.1 ≤ σ.j 0) (hx : p0.2 ≤ σ.y 0) (t : ℕ) :
    (Finite.traj (model p dt hdt gf hs).toModel p0 t).1 ≤ σ.j t :=
  (Finite.dominatesD _ p0 h0 σ hj hx t).1

/-- **General planner: a higher state or deeper start never surfaces earlier.** -/
theorem gen_mono_start (dt : ℝ) (hdt : 0 < dt) (gf : ℝ → ℝ) (hs : HoldSafe p gf)
    {p0 p1 : ℕ × (Fin n → ℝ)} (h0 : (model p dt hdt gf hs).F p0.1 p0.2)
    (h1 : (model p dt hdt gf hs).F p1.1 p1.2) (hj : p0.1 ≤ p1.1) (hx : p0.2 ≤ p1.2) (t : ℕ) :
    (Finite.traj (model p dt hdt gf hs).toModel p0 t).1
      ≤ (Finite.traj (model p dt hdt gf hs).toModel p1 t).1 :=
  Finite.mono_start _ h0 h1 hj hx t

/-- **General planner: a lower GF schedule never surfaces earlier.** -/
theorem gen_conservative (dt : ℝ) (hdt : 0 < dt) (gf gf' : ℝ → ℝ) (hs : HoldSafe p gf)
    (hle : ∀ s, gf s ≤ gf' s) (p0 : ℕ × (Fin n → ℝ)) (h0 : (model p dt hdt gf hs).F p0.1 p0.2)
    (t : ℕ) :
    (Finite.traj (model p dt hdt gf' (holdSafe_mono p hs hle)).toModel p0 t).1
      ≤ (Finite.traj (model p dt hdt gf hs).toModel p0 t).1 :=
  Finite.looser (model p dt hdt gf hs).toModel (model p dt hdt gf' (holdSafe_mono p hs hle)).toModel
    rfl rfl
    (fun j x hx i => (hx i).trans (tol_gf_mono p i (p.stop_nonneg j) (hle _))) p0 h0 t

/-- **General planner: time consistency.** -/
theorem gen_consistent (dt : ℝ) (hdt : 0 < dt) (gf : ℝ → ℝ) (hs : HoldSafe p gf)
    (p0 : ℕ × (Fin n → ℝ)) (s t : ℕ) :
    Finite.traj (model p dt hdt gf hs).toModel p0 (s + t)
      = Finite.traj (model p dt hdt gf hs).toModel
          (Finite.traj (model p dt hdt gf hs).toModel p0 s) t :=
  Finite.traj_shift _ p0 s t

/-! ## Bottom phases -/

/-- Tissue state after a sampled bottom phase: depth `z t` held for `dt` at sample `t`. -/
noncomputable def expo (dt : ℝ) (z : ℕ → ℝ) (x0 : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x0
  | t + 1 => fun i => flow (p.k i) (p.qi (z t)) dt (expo dt z x0 t i)

/-- **A profile at least as deep at every sample leaves every compartment at least as high.** -/
theorem expo_mono {dt : ℝ} (hdt : 0 ≤ dt) {z z' : ℕ → ℝ} (hz : ∀ t, z t ≤ z' t)
    {x0 x0' : Fin n → ℝ} (hx : x0 ≤ x0') : ∀ t, expo p dt z x0 t ≤ expo p dt z' x0' t := by
  intro t
  induction t with
  | zero => exact hx
  | succ t ih =>
    intro i
    exact (flow_mono_x' (ih i)).trans (flow_mono_q' (p.k_pos i).le hdt (p.qi_mono (hz t)))

lemma le_flow_of_le {k q t x : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) (h : x ≤ q) : x ≤ flow k q t x := by
  unfold flow
  have h1 : exp (-(k * t)) ≤ 1 := by rw [exp_le_one_iff]; nlinarith
  nlinarith

lemma flow_lt_of_lt {k q t x : ℝ} (hk : 0 < k) (ht : 0 < t) (h : q < x) : flow k q t x < x := by
  unfold flow
  have h1 : exp (-(k * t)) < 1 := by
    rw [show (1:ℝ) = exp 0 from exp_zero.symm]; exact exp_lt_exp.mpr (by nlinarith)
  nlinarith

/-- Holding `m` more samples at depth `z`. -/
noncomputable def holdN (dt z : ℝ) (m : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (flow (p.k i) (p.qi z) dt)^[m] (x i)

/-- **Longer at a depth where every compartment is loading leaves every compartment higher.** -/
theorem holdN_ge {dt z : ℝ} (hdt : 0 ≤ dt) {x : Fin n → ℝ} (hload : ∀ i, x i ≤ p.qi z) (m : ℕ) :
    x ≤ holdN p dt z m x := by
  intro i
  unfold holdN
  suffices H : ∀ m, x i ≤ (flow (p.k i) (p.qi z) dt)^[m] (x i) ∧
      (flow (p.k i) (p.qi z) dt)^[m] (x i) ≤ p.qi z from (H m).1
  intro m
  induction m with
  | zero => exact ⟨le_rfl, hload i⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨ih.1.trans (le_flow_of_le (p.k_pos i).le hdt ih.2),
      flow_le_of (p.k_pos i).le hdt ih.2 le_rfl⟩

/-- **Where a compartment is off-gassing, a longer hold lowers it**: the premise of
`holdN_ge` cannot be dropped. -/
theorem hold_lowers {dt z : ℝ} (hdt : 0 < dt) {x : Fin n → ℝ} (i : Fin n) (hoff : p.qi z < x i) :
    holdN p dt z 1 x i < x i := by
  unfold holdN; simpa using flow_lt_of_lt (p.k_pos i) hdt hoff

/-- **End to end: a longer hold at the ascent level, with every compartment loading, never
surfaces earlier.** -/
theorem gen_longer (dt : ℝ) (hdt : 0 < dt) (gf : ℝ → ℝ) (hs : HoldSafe p gf) (j : ℕ)
    {x : Fin n → ℝ} (hload : ∀ i, x i ≤ p.qi (p.h * j)) (m : ℕ)
    (h0 : (model p dt hdt gf hs).F j x) (h1 : (model p dt hdt gf hs).F j (holdN p dt (p.h * j) m x))
    (t : ℕ) :
    (Finite.traj (model p dt hdt gf hs).toModel (j, x) t).1
      ≤ (Finite.traj (model p dt hdt gf hs).toModel (j, holdN p dt (p.h * j) m x) t).1 :=
  gen_mono_start p dt hdt gf hs (p0 := (j, x)) (p1 := (j, holdN p dt (p.h * j) m x)) h0 h1 le_rfl (holdN_ge p hdt.le hload m) t

/-- **End to end: a bottom phase at least as deep at every sample, from a state no lower, never
surfaces earlier**, when the ascent starts no shallower. -/
theorem gen_deeper (dt : ℝ) (hdt : 0 < dt) (gf : ℝ → ℝ) (hs : HoldSafe p gf)
    {z z' : ℕ → ℝ} (hz : ∀ t, z t ≤ z' t) {x0 x0' : Fin n → ℝ} (hx : x0 ≤ x0') (T : ℕ)
    {j j' : ℕ} (hj : j ≤ j')
    (h0 : (model p dt hdt gf hs).F j (expo p dt z x0 T))
    (h1 : (model p dt hdt gf hs).F j' (expo p dt z' x0' T)) (t : ℕ) :
    (Finite.traj (model p dt hdt gf hs).toModel (j, expo p dt z x0 T) t).1
      ≤ (Finite.traj (model p dt hdt gf hs).toModel (j', expo p dt z' x0' T) t).1 :=
  gen_mono_start p dt hdt gf hs (p0 := (j, expo p dt z x0 T)) (p1 := (j', expo p dt z' x0' T))
    h0 h1 hj (expo_mono p hdt.le hz hx T) t

end Marsh.Gen
