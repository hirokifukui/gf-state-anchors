import Marsh.FiniteRate

/-!
# ZHL-16C with a finite ascent rate and a GF schedule fixed in advance

Time step `dt > 0`: one step holds at a stop or ascends 3 m (rate `3/dt` m/min) with the linear
(Schreiner) ramp exposure.
-/

open Real

namespace Marsh.P16

/-- Schreiner ramp from inspired `qa` to `qb` over `dt`. -/
noncomputable def ramp (k qa qb dt x : ℝ) : ℝ :=
  qa + (qb - qa) / dt * (dt - 1 / k) - (qa - x - (qb - qa) / dt / k) * exp (-(k * dt))

lemma ramp_mono {k qa qb dt x y : ℝ} (h : x ≤ y) : ramp k qa qb dt x ≤ ramp k qa qb dt y := by
  unfold ramp; nlinarith [exp_pos (-(k * dt))]

/-- Ascending exposes to lower pressures than holding at the start depth. -/
lemma ramp_le_flow {k qa qb dt x : ℝ} (hk : 0 < k) (hdt : 0 < dt) (hq : qb ≤ qa) :
    ramp k qa qb dt x ≤ flow k qa dt x := by
  unfold ramp flow
  have hu := add_one_le_exp (-(k * dt))
  have e : qa + (qb - qa) / dt * (dt - 1 / k) - (qa - x - (qb - qa) / dt / k) * exp (-(k * dt))
      - (qa + (x - qa) * exp (-(k * dt)))
      = (qb - qa) / dt * (dt - (1 - exp (-(k * dt))) / k) := by field_simp; ring
  have hR : (qb - qa) / dt ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hdt.le
  have hD : 0 ≤ dt - (1 - exp (-(k * dt))) / k := by
    rw [sub_nonneg, div_le_iff₀ hk]; nlinarith
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hR hD]

/-- ... and to higher pressures than holding at the end depth. -/
lemma flow_le_ramp {k qa qb dt x : ℝ} (hk : 0 < k) (hdt : 0 < dt) (hq : qb ≤ qa) :
    flow k qb dt x ≤ ramp k qa qb dt x := by
  unfold ramp flow
  have hu := add_one_le_exp (k * dt)
  have hE : exp (-(k * dt)) * exp (k * dt) = 1 := by rw [← exp_add]; simp
  have hpos := exp_pos (-(k * dt))
  have key : 0 ≤ 1 - exp (-(k * dt)) - k * dt * exp (-(k * dt)) := by nlinarith
  have e : qa + (qb - qa) / dt * (dt - 1 / k) - (qa - x - (qb - qa) / dt / k) * exp (-(k * dt))
      - (qb + (x - qb) * exp (-(k * dt)))
      = -((qb - qa) / dt / k) * (1 - exp (-(k * dt)) - k * dt * exp (-(k * dt))) := by
    field_simp; ring
  have hR : 0 ≤ -((qb - qa) / dt / k) := by
    rw [neg_nonneg]; exact div_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hdt.le) hk.le
  nlinarith [mul_nonneg hR key]

/-- ZHL-16C, finite ascent rate, GF schedule `gf` (non-negative) fixed in advance. -/
noncomputable def finiteModel (dt : ℝ) (hdt : 0 < dt) (gf : ℕ → ℝ) (hgf : ∀ j, 0 ≤ gf j) :
    Finite.Model (Fin 16 → ℝ) where
  Φ j x i := flow (kk i) (q (3 * j)) dt (x i)
  Ψ j x i := ramp (kk i) (q (3 * j)) (q (3 * j - 3)) dt (x i)
  F j x := ∀ i, x i ≤ tol i (3 * j) (gf j)
  Φ_mono j x y h i := flow_mono_x' (h i)
  Ψ_mono j x y h i := ramp_mono (h i)
  Ψ_le_Φ j x i := ramp_le_flow (kk_pos i) hdt (q_mono (by linarith))
  Φ_level j j' x h i := flow_mono_q' (kk_pos i).le hdt.le (q_mono (by
    have : (j : ℝ) ≤ j' := by exact_mod_cast h
    linarith))
  Φ_le_Ψ j j' x h i := by
    have hjj : (3 * (j : ℝ)) ≤ 3 * j' - 3 := by
      have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h
      linarith
    exact (flow_mono_q' (kk_pos i).le hdt.le (q_mono hjj)).trans
      (flow_le_ramp (kk_pos i) hdt (q_mono (by linarith)))
  F_down j x y h hy i := (h i).trans (hy i)
  F_stay j x hx i := flow_le_of (kk_pos i).le hdt.le (hx i)
    (q_le_tol i (by positivity) (hgf j))

/-- **Finite rate: a lower GF schedule never surfaces earlier.** -/
theorem finite_conservative (dt : ℝ) (hdt : 0 < dt) (gf gf' : ℕ → ℝ) (hgf : ∀ j, 0 ≤ gf j)
    (hle : ∀ j, gf j ≤ gf' j) (p0 : ℕ × (Fin 16 → ℝ))
    (h0 : (finiteModel dt hdt gf hgf).F p0.1 p0.2) (t : ℕ) :
    (Finite.traj (finiteModel dt hdt gf' (fun j => (hgf j).trans (hle j))) p0 t).1
      ≤ (Finite.traj (finiteModel dt hdt gf hgf) p0 t).1 := by
  refine Finite.looser (finiteModel dt hdt gf hgf)
    (finiteModel dt hdt gf' (fun j => (hgf j).trans (hle j))) rfl rfl
    (fun j x h i => (h i).trans ?_) p0 h0 t
  unfold tol
  have hb := bC_pos i; have hb1 := bC_le_one i; have ha := aC_nonneg i
  have hP : 0 < Pa (3 * j) := by unfold Pa; positivity
  have : Pa (3 * j) ≤ Pa (3 * j) / bC i := by rw [le_div_iff₀ hb]; nlinarith
  nlinarith [hle j]

end Marsh.P16
