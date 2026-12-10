import Marsh.GF

/-!
# A concrete anchor-paradox instance (ZHL-16C compartment 5, GF 30/70, air)

Half-time 27 min, `a = 0.62`, `b = 0.8126` (Marsh form `M = a + P_a / b`), water vapour 0.0627,
`F_N₂ = 0.79`, 10 m per bar. Stops 9 / 6 / 3 m, tissue 1.9 bar on arrival.
Standard: first stop 6 m (anchor 6). Deep: 1 minute at 9 m first (anchor 9).
The deep schedule has strictly less total stop time.
-/

open Real

namespace Marsh.Example

noncomputable def k5 : ℝ := log 2 / 27
noncomputable def a5 : ℝ := 0.62
noncomputable def b5 : ℝ := 5000 / 4063        -- 1 / 0.8126
noncomputable def q9 : ℝ := 0.79 * (1 + 9 / 10 - 0.0627)
noncomputable def q6 : ℝ := 0.79 * (1 + 6 / 10 - 0.0627)
noncomputable def q3 : ℝ := 0.79 * (1 + 3 / 10 - 0.0627)
noncomputable def p5 : ℝ := 1.9
/-- Surface ceiling at `gf_hi = 0.7` (anchor-independent). -/
noncomputable def Cs5 : ℝ := 1 + 0.7 * (a5 + b5 * 1 - 1)

lemma k5_pos : 0 < k5 := div_pos (log_pos (by norm_num)) (by norm_num)

lemma k5_lt : k5 < 0.6931471808 / 27 := by
  unfold k5; have := log_two_lt_d9; linarith

theorem paradox_instance :
    Tdeep k5 q9 q6 q3 p5 (tolGF a5 b5 0.3 0.7 9 3 1.3) Cs5 1
      < Tstd k5 q6 q3 p5 (tolGF a5 b5 0.3 0.7 6 3 1.3) Cs5 := by
  have hk := k5_pos
  have hkl := k5_lt
  have hC : q6 < tolGF a5 b5 0.3 0.7 6 3 1.3 := by
    norm_num [tolGF, gfAt, q6, a5, b5]
  have hCC : tolGF a5 b5 0.3 0.7 6 3 1.3 < tolGF a5 b5 0.3 0.7 9 3 1.3 := by
    norm_num [tolGF, gfAt, a5, b5]
  have hCp : tolGF a5 b5 0.3 0.7 9 3 1.3 < p5 := by
    norm_num [tolGF, gfAt, a5, b5, p5]
  -- binding after the 1-minute deep stop: exp(-k) ≥ 1 - k
  have hbind : tolGF a5 b5 0.3 0.7 9 3 1.3 < flow k5 q9 1 p5 := by
    unfold flow
    have he := Real.add_one_le_exp (-(k5 * 1))
    have hq : 0 < p5 - q9 := by norm_num [p5, q9]
    have : (p5 - q9) * (-(k5 * 1) + 1) ≤ (p5 - q9) * exp (-(k5 * 1)) :=
      mul_le_mul_of_nonneg_left he hq.le
    have hn : tolGF a5 b5 0.3 0.7 9 3 1.3 < q9 + (p5 - q9) * (1 - 0.6931471808 / 27) := by
      norm_num [tolGF, gfAt, a5, b5, p5, q9]
    nlinarith
  -- the anchor gain exceeds one minute: log X ≥ 1 - 1/X > k
  have hh : (1 : ℝ) < Tstd k5 q6 q3 p5 (tolGF a5 b5 0.3 0.7 6 3 1.3) Cs5
      - Tdeep k5 q9 q6 q3 p5 (tolGF a5 b5 0.3 0.7 9 3 1.3) Cs5 0 := by
    rw [gap_eq hC hCC hCp (by norm_num [q3, q6]) (by norm_num [q3, Cs5, a5, b5])]
    rw [lt_div_iff₀ hk, one_mul]
    set X := (tolGF a5 b5 0.3 0.7 9 3 1.3 - q6) * (tolGF a5 b5 0.3 0.7 6 3 1.3 - q3) /
      ((tolGF a5 b5 0.3 0.7 6 3 1.3 - q6) * (tolGF a5 b5 0.3 0.7 9 3 1.3 - q3)) with hX
    have hXpos : 0 < X := by rw [hX]; norm_num [tolGF, gfAt, a5, b5, q6, q3]
    have hlog := Real.one_sub_inv_le_log_of_pos hXpos
    have hnum : 0.6931471808 / 27 < 1 - X⁻¹ := by
      rw [hX]; norm_num [tolGF, gfAt, a5, b5, q6, q3]
    linarith
  exact deep_stop_shortens hk hC hCC (by norm_num [q9, p5]) (by norm_num) hbind hh

end Marsh.Example
