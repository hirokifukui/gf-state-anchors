import Marsh.Flow

/-!
# Gradient-factor ceilings are anchor-dependent (extension beyond Marsh)

Marsh's ceilings `M(P_a) = a + b P_a` depend on depth only. Under gradient factors the
tolerated pressure at depth `z` is
`P_a + gf(z) (M(P_a) - P_a)`, with `gf(z) = gf_hi + (gf_lo - gf_hi) z / z_anchor`,
where the anchor is a property of the path (e.g. the first stop). We prove:

* anchor monotonicity: a deeper anchor loosens every shallower ceiling;
* strictness, hence path dependence of the ceiling;
* the required one-compartment dwell is antitone in the ceiling;
* the anchor paradox: declaring a deeper anchor (a zero-length deep stop, tissue state
  unchanged) strictly shortens a binding stop.
-/

open Real

namespace Marsh

/-- Gradient factor at depth `z` for anchor `za`. -/
noncomputable def gfAt (glo ghi za z : ℝ) : ℝ := ghi + (glo - ghi) * (z / za)

/-- GF-tolerated tissue pressure at depth `z` (ambient `Pa`), Marsh ceiling `a + b Pa`. -/
noncomputable def tolGF (a b glo ghi za z Pa : ℝ) : ℝ :=
  Pa + gfAt glo ghi za z * (a + b * Pa - Pa)

lemma gfAt_anchor_mono {glo ghi za za' z : ℝ} (hg : glo ≤ ghi) (hz : 0 ≤ z)
    (ha : 0 < za) (haa : za ≤ za') : gfAt glo ghi za z ≤ gfAt glo ghi za' z := by
  unfold gfAt
  have : z / za' ≤ z / za := div_le_div_of_nonneg_left hz ha haa
  nlinarith

lemma gfAt_anchor_strict {glo ghi za za' z : ℝ} (hg : glo < ghi) (hz : 0 < z)
    (ha : 0 < za) (haa : za < za') : gfAt glo ghi za z < gfAt glo ghi za' z := by
  unfold gfAt
  have : z / za' < z / za := div_lt_div_of_pos_left hz ha haa
  nlinarith

/-- **Anchor monotonicity.** A deeper anchor gives a (weakly) looser ceiling at every depth. -/
theorem tolGF_anchor_mono {a b glo ghi za za' z Pa : ℝ} (hg : glo ≤ ghi) (hz : 0 ≤ z)
    (ha : 0 < za) (haa : za ≤ za') (hM : Pa ≤ a + b * Pa) :
    tolGF a b glo ghi za z Pa ≤ tolGF a b glo ghi za' z Pa := by
  unfold tolGF
  have := gfAt_anchor_mono hg hz ha haa
  nlinarith

/-- Strict version: the GF ceiling is not a function of depth alone. -/
theorem tolGF_anchor_strict {a b glo ghi za za' z Pa : ℝ} (hg : glo < ghi) (hz : 0 < z)
    (ha : 0 < za) (haa : za < za') (hM : Pa < a + b * Pa) :
    tolGF a b glo ghi za z Pa < tolGF a b glo ghi za' z Pa := by
  unfold tolGF
  have := gfAt_anchor_strict hg hz ha haa
  nlinarith

/-- Feasible tissue states at depth `z` grow with the anchor. -/
theorem feasible_anchor_mono {a b glo ghi za za' z Pa p : ℝ} (hg : glo ≤ ghi) (hz : 0 ≤ z)
    (ha : 0 < za) (haa : za ≤ za') (hM : Pa ≤ a + b * Pa)
    (hp : p ≤ tolGF a b glo ghi za z Pa) : p ≤ tolGF a b glo ghi za' z Pa :=
  hp.trans (tolGF_anchor_mono hg hz ha haa hM)

/-! ### Required dwell in one compartment -/

/-- Time for an off-gassing compartment (`q < C < p`) to fall from `p` to `C`. -/
noncomputable def dwellReq (k q p C : ℝ) : ℝ := log ((p - q) / (C - q)) / k

/-- The stop clears exactly after the required dwell. -/
theorem flow_le_iff_dwell {k q p C τ : ℝ} (hk : 0 < k) (hqC : q < C) (hCp : C < p) :
    flow k q τ p ≤ C ↔ dwellReq k q p C ≤ τ := by
  unfold flow dwellReq
  have hpq : 0 < p - q := by linarith
  have hCq : 0 < C - q := by linarith
  rw [div_le_iff₀ hk, ← sub_le_sub_iff_right q]
  simp only [add_sub_cancel_left]
  rw [← le_div_iff₀' hpq, ← log_le_log_iff (exp_pos _) (div_pos hCq hpq), log_exp,
    log_div hCq.ne' hpq.ne', log_div hpq.ne' hCq.ne']
  constructor <;> intro h <;> linarith

/-- The required dwell is strictly antitone in the ceiling. -/
theorem dwellReq_strictAnti {k q p C C' : ℝ} (hk : 0 < k) (hqC : q < C) (hCC : C < C')
    (hC'p : C' ≤ p) : dwellReq k q p C' < dwellReq k q p C := by
  unfold dwellReq
  have hpq : 0 < p - q := by linarith
  apply div_lt_div_of_pos_right _ hk
  apply log_lt_log (div_pos hpq (by linarith))
  exact div_lt_div_of_pos_left hpq (by linarith) (by linarith)

lemma dwellReq_pos {k q p C : ℝ} (hk : 0 < k) (hqC : q < C) (hCp : C < p) :
    0 < dwellReq k q p C := by
  unfold dwellReq
  apply div_pos _ hk
  apply log_pos
  rw [one_lt_div (by linarith)]; linarith

/-- **Anchor paradox.** Same tissue state, same stop depth: declaring a deeper anchor
(a zero-length deep stop) strictly shortens a stop that binds under the shallower anchor,
or removes it entirely. -/
theorem anchor_paradox {k q p a b glo ghi za za' z Pa : ℝ} (hk : 0 < k)
    (hg : glo < ghi) (hz : 0 < z) (ha : 0 < za) (haa : za < za') (hM : Pa < a + b * Pa)
    (hq : q < tolGF a b glo ghi za z Pa) :
    (tolGF a b glo ghi za' z Pa < p ∧
        dwellReq k q p (tolGF a b glo ghi za' z Pa) < dwellReq k q p (tolGF a b glo ghi za z Pa))
      ∨ p ≤ tolGF a b glo ghi za' z Pa := by
  have hlt := tolGF_anchor_strict (a := a) (b := b) hg hz ha haa hM
  rcases lt_or_ge (tolGF a b glo ghi za' z Pa) p with h | h
  · exact Or.inl ⟨h, dwellReq_strictAnti hk hq hlt h.le⟩
  · exact Or.inr h

/-- In particular the stop under the deeper anchor never takes longer. -/
theorem anchor_dwell_le {k q p a b glo ghi za za' z Pa τ : ℝ}
    (hg : glo ≤ ghi) (hz : 0 ≤ z) (ha : 0 < za) (haa : za ≤ za') (hM : Pa ≤ a + b * Pa)
    (hτ : flow k q τ p ≤ tolGF a b glo ghi za z Pa) :
    flow k q τ p ≤ tolGF a b glo ghi za' z Pa :=
  feasible_anchor_mono hg hz ha haa hM hτ

/-! ### The paradox in a three-stop, one-compartment schedule

Travel is instantaneous (Marsh's maximal-rate limit). Stops at depths `z₂ > z₁ > z₀ > 0`,
inspired pressures `q₂ > q₁ > q₀` there; leave `z₁` once the tissue is below the ceiling
`C` at `z₀`, leave `z₀` once below the surface ceiling `Cs` (anchor-independent, `gf(0) = gf_hi`).
Standard: first stop `z₁` (anchor `z₁`). Deep: stop `h` at `z₂` first (anchor `z₂`), which makes
the ceiling at `z₀` looser, `C < C'`. -/

/-- Total stop time of the standard schedule. -/
noncomputable def Tstd (k q1 q0 p C Cs : ℝ) : ℝ := dwellReq k q1 p C + dwellReq k q0 C Cs

/-- Total stop time with a deep stop of length `h` at inspired pressure `q2`. -/
noncomputable def Tdeep (k q2 q1 q0 p C' Cs h : ℝ) : ℝ :=
  h + dwellReq k q1 (flow k q2 h p) C' + dwellReq k q0 C' Cs

/-- The anchor gain: what a looser intermediate ceiling saves at zero deep-stop time. -/
theorem Tstd_sub_Tdeep_zero {k q2 q1 q0 p C C' Cs : ℝ} (hk : 0 < k) (hq : q0 < q1)
    (hC : q1 < C) (hCC : C < C') (hCp : C' < p) (hs : q0 < Cs) :
    Tdeep k q2 q1 q0 p C' Cs 0 < Tstd k q1 q0 p C Cs := by
  unfold Tdeep Tstd dwellReq
  simp only [mul_zero, neg_zero, exp_zero, mul_one, flow, zero_add]
  rw [show q2 + (p - q2) = p by ring]
  rw [← sub_pos, show ∀ x y u v : ℝ, x / k + y / k - (u / k + v / k) = (x + y - u - v) / k by
    intros; ring]
  apply div_pos _ hk
  have h1 : 0 < p - q1 := by linarith
  have hC1 : 0 < C - q1 := by linarith
  have hC1' : 0 < C' - q1 := by linarith
  have hC0 : 0 < C - q0 := by linarith
  have hC0' : 0 < C' - q0 := by linarith
  have hs0 : 0 < Cs - q0 := by linarith
  rw [log_div h1.ne' hC1.ne', log_div h1.ne' hC1'.ne', log_div hC0.ne' hs0.ne',
    log_div hC0'.ne' hs0.ne']
  have key : (C' - q0) * (C - q1) < (C' - q1) * (C - q0) := by nlinarith
  have := log_lt_log (mul_pos hC0' hC1) key
  rw [log_mul hC0'.ne' hC1.ne', log_mul hC1'.ne' hC0.ne'] at this
  linarith

/-- **Anchor paradox with a real deep stop.** If the deep stop off-gasses (`q₂ < p`), then
every deep-stop length below the anchor gain still shortens the total stop time. -/
theorem deep_stop_shortens {k q2 q1 q0 p C C' Cs h : ℝ} (hk : 0 < k)
    (hC : q1 < C) (hCC : C < C')
    (hq2 : q2 ≤ p) (hh0 : 0 ≤ h) (hbind : C' < flow k q2 h p)
    (hh : h < Tstd k q1 q0 p C Cs - Tdeep k q2 q1 q0 p C' Cs 0) :
    Tdeep k q2 q1 q0 p C' Cs h < Tstd k q1 q0 p C Cs := by
  have hp' : flow k q2 h p ≤ p := by
    unfold flow
    have := exp_neg_mul_le_one hk.le hh0
    nlinarith
  have hmono : dwellReq k q1 (flow k q2 h p) C' ≤ dwellReq k q1 p C' := by
    unfold dwellReq
    apply div_le_div_of_nonneg_right _ hk.le
    apply log_le_log (div_pos (by linarith) (by linarith))
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have h0 : Tdeep k q2 q1 q0 p C' Cs 0 = dwellReq k q1 p C' + dwellReq k q0 C' Cs := by
    unfold Tdeep; simp [flow]
  rw [h0] at hh
  unfold Tdeep
  linarith

/-- GF instantiation: the two intermediate ceilings come from anchors `z₁ < z₂`. -/
theorem gf_deep_stop_shortens {k q2 q1 q0 p Cs h a b glo ghi z1 z2 z0 Pa0 : ℝ} (hk : 0 < k)
    (hg : glo < ghi) (hz : 0 < z0) (ha : 0 < z1) (haa : z1 < z2) (hM : Pa0 < a + b * Pa0)
    (hC : q1 < tolGF a b glo ghi z1 z0 Pa0) (hq2 : q2 ≤ p) (hh0 : 0 ≤ h)
    (hbind : tolGF a b glo ghi z2 z0 Pa0 < flow k q2 h p)
    (hh : h < Tstd k q1 q0 p (tolGF a b glo ghi z1 z0 Pa0) Cs
            - Tdeep k q2 q1 q0 p (tolGF a b glo ghi z2 z0 Pa0) Cs 0) :
    Tdeep k q2 q1 q0 p (tolGF a b glo ghi z2 z0 Pa0) Cs h
      < Tstd k q1 q0 p (tolGF a b glo ghi z1 z0 Pa0) Cs :=
  deep_stop_shortens hk hC (tolGF_anchor_strict hg hz ha haa hM) hq2 hh0 hbind hh

/-- The anchor gain in closed form. -/
theorem gap_eq {k q2 q1 q0 p C C' Cs : ℝ} (hC : q1 < C) (hCC : C < C') (hCp : C' < p)
    (hq : q0 < q1) (hs : q0 < Cs) :
    Tstd k q1 q0 p C Cs - Tdeep k q2 q1 q0 p C' Cs 0
      = log ((C' - q1) * (C - q0) / ((C - q1) * (C' - q0))) / k := by
  unfold Tdeep Tstd dwellReq
  simp only [mul_zero, neg_zero, exp_zero, mul_one, flow, zero_add]
  rw [show q2 + (p - q2) = p by ring]
  have h1 : 0 < p - q1 := by linarith
  have hC1 : 0 < C - q1 := by linarith
  have hC1' : 0 < C' - q1 := by linarith
  have hC0 : 0 < C - q0 := by linarith
  have hC0' : 0 < C' - q0 := by linarith
  have hs0 : 0 < Cs - q0 := by linarith
  rw [log_div h1.ne' hC1.ne', log_div h1.ne' hC1'.ne', log_div hC0.ne' hs0.ne',
    log_div hC0'.ne' hs0.ne', log_div (mul_pos hC1' hC0).ne' (mul_pos hC1 hC0').ne',
    log_mul hC1'.ne' hC0.ne', log_mul hC1.ne' hC0'.ne']
  ring

/-! ### Necessity: an anchor that steps deeper with the tissue load breaks monotonicity -/

lemma continuousAt_dwellReq {k q p C : ℝ} (hqC : q < C) (hp : q < p) :
    ContinuousAt (fun p => dwellReq k q p C) p := by
  unfold dwellReq
  apply ContinuousAt.div_const
  apply ContinuousAt.log
  · exact ((continuous_id.sub continuous_const).div_const _).continuousAt
  · exact (div_pos (by linarith) (by linarith)).ne'

/-- **Anchor jump ⇒ bottom-time paradox.** Let the intermediate ceiling be `C` for arrival tissue
`p < p*` and the looser `C'` (deeper anchor) for `p ≥ p*`. Then some lighter state `p < p*` needs
strictly more stop time than `p*`. -/
theorem anchor_jump_violation {k q1 q0 C C' Cs pstar : ℝ} (hk : 0 < k) (hq : q0 < q1)
    (hC : q1 < C) (hCC : C < C') (hCp : C' < pstar) (hs : q0 < Cs) :
    ∃ p, C < p ∧ p < pstar ∧ Tstd k q1 q0 pstar C' Cs < Tstd k q1 q0 p C Cs := by
  have hG : 0 < Tstd k q1 q0 pstar C Cs - Tstd k q1 q0 pstar C' Cs := by
    have := Tstd_sub_Tdeep_zero (q2 := q1) hk hq hC hCC hCp hs
    unfold Tdeep at this; simp only [flow, mul_zero, neg_zero, exp_zero, mul_one, zero_add,
      show q1 + (pstar - q1) = pstar by ring] at this
    unfold Tstd at this ⊢; linarith
  set G := Tstd k q1 q0 pstar C Cs - Tstd k q1 q0 pstar C' Cs
  have hcont : ContinuousAt (fun p => Tstd k q1 q0 p C Cs) pstar := by
    unfold Tstd
    exact (continuousAt_dwellReq hC (by linarith)).add continuousAt_const
  have hev : ∀ᶠ p in nhds pstar, Tstd k q1 q0 pstar C Cs - G < Tstd k q1 q0 p C Cs :=
    hcont.eventually (lt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ p in nhds pstar, C < p := lt_mem_nhds (by linarith)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hev.and hev2)
  refine ⟨pstar - ε / 2, (hball ?_).2, by linarith, ?_⟩
  · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · have := (hball (show dist (pstar - ε / 2) pstar < ε by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).1
    linarith

/-! ### Normalisation by constant GFs -/

/-- Between the anchor and the surface the GF line lies between `GF_lo` and `GF_hi`. -/
lemma gfAt_mem {glo ghi za z : ℝ} (hg : glo ≤ ghi) (ha : 0 < za) (hz : 0 ≤ z) (hza : z ≤ za) :
    glo ≤ gfAt glo ghi za z ∧ gfAt glo ghi za z ≤ ghi := by
  unfold gfAt
  have h0 : 0 ≤ z / za := div_nonneg hz ha.le
  have h1 : z / za ≤ 1 := (div_le_one ha).mpr hza
  constructor <;> nlinarith

/-- **Normalisation.** For any anchor, compliance with the constant `GF_lo` implies compliance with
the GF line, which implies compliance with the constant `GF_hi`. Constant-GF compliance is
anchor-free, so the certified constant GF of a plan does not depend on any declared anchor. -/
theorem tolGF_sandwich {a b glo ghi za z Pa : ℝ} (hg : glo ≤ ghi) (ha : 0 < za) (hz : 0 ≤ z)
    (hza : z ≤ za) (hM : Pa ≤ a + b * Pa) :
    Pa + glo * (a + b * Pa - Pa) ≤ tolGF a b glo ghi za z Pa ∧
      tolGF a b glo ghi za z Pa ≤ Pa + ghi * (a + b * Pa - Pa) := by
  obtain ⟨h1, h2⟩ := gfAt_mem hg ha hz hza
  unfold tolGF
  have hd : 0 ≤ a + b * Pa - Pa := by linarith
  constructor <;> nlinarith

end Marsh
