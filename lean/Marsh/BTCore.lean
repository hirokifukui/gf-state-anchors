import Marsh.P16Core

/-! Quantities of the bottom-time paradox instance (21 m, 71 vs 72 min, GF 30/70). -/

open Real

namespace Marsh.P16

noncomputable def B71 (i : Fin 16) : ℝ := flow (kk i) (q 21) 71 (q 0)
noncomputable def A9 (i : Fin 16) (t : ℝ) : ℝ := flow (kk i) (q 9) t (B71 i)
noncomputable def A6 (i : Fin 16) (t : ℝ) : ℝ := flow (kk i) (q 6) t (A9 i 7)
noncomputable def A3 (i : Fin 16) (t : ℝ) : ℝ := flow (kk i) (q 3) t (A6 i 16)
noncomputable def B72 (i : Fin 16) : ℝ := flow (kk i) (q 21) 72 (q 0)
noncomputable def C9 (i : Fin 16) (t : ℝ) : ℝ := flow (kk i) (q 9) t (B72 i)
noncomputable def C6 (i : Fin 16) (t : ℝ) : ℝ := flow (kk i) (q 6) t (C9 i 3)
noncomputable def C3 (i : Fin 16) (t : ℝ) : ℝ := flow (kk i) (q 3) t (C6 i 16)

end Marsh.P16
