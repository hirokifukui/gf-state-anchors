import Marsh.P16Greedy

/-!
# The monotone wrapper

For any planner `T` on a finite grid `G` of inputs ordered by "lighter than" (shorter or shallower
bottom phase, higher GF), `W x = max {T y | y ∈ G, y ≤ x}` is monotone, never below `T`, and is the
least monotone majorant: no monotone repair of `T` adds less time anywhere. The extra time is
spent at the last stop, which keeps the plan GF-compliant.
-/

namespace Marsh.Wrapper

open Classical

variable {I : Type*} [Preorder I] (G : Finset I) (T : I → ℝ)

/-- The envelope. -/
noncomputable def W (x : I) : ℝ :=
  (insert x (G.filter (· ≤ x))).sup' (Finset.insert_nonempty _ _) T

lemma le_W (x : I) : T x ≤ W G T x := Finset.le_sup' T (Finset.mem_insert_self _ _)

lemma W_mono {x x' : I} (hx : x ∈ G) (h : x ≤ x') : W G T x ≤ W G T x' := by
  unfold W
  refine Finset.sup'_le _ _ fun y hy => Finset.le_sup' T ?_
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx, h⟩)
  · obtain ⟨hyG, hyx⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyG, hyx.trans h⟩)

/-- **Least monotone majorant.** -/
lemma W_least (M : I → ℝ) (hM : ∀ y ∈ G, ∀ x ∈ G, y ≤ x → M y ≤ M x) (hTM : ∀ y ∈ G, T y ≤ M y)
    {x : I} (hx : x ∈ G) : W G T x ≤ M x := by
  unfold W
  refine Finset.sup'_le _ _ fun y hy => ?_
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact hTM _ hx
  · obtain ⟨hyG, hyx⟩ := Finset.mem_filter.mp hy
    exact (hTM y hyG).trans (hM y hyG x hx hyx)

/-- `W = T` exactly when `T` is already monotone on the grid. -/
lemma W_eq_of_mono (hT : ∀ y ∈ G, ∀ x ∈ G, y ≤ x → T y ≤ T x) {x : I} (hx : x ∈ G) :
    W G T x = T x :=
  le_antisymm (W_least G T T hT (fun _ _ => le_rfl) hx) (le_W G T x)

end Marsh.Wrapper

namespace Marsh.P16
open Real

/-- Holding longer at a stop keeps any ceiling that both the state and the inspired pressure meet. -/
lemma flow_le_of {k qz t Y Mx : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) (hY : Y ≤ Mx) (hq : qz ≤ Mx) :
    flow k qz t Y ≤ Mx := by
  unfold flow
  have h1 : exp (-(k * t)) ≤ 1 := by rw [exp_le_one_iff]; nlinarith
  have h0 := exp_pos (-(k * t))
  nlinarith

/-- **Padding the 3 m stop is safe**: if the plan surfaces compliant with GF `g ≥ 0`, any extra time
at 3 m keeps the surfacing check and the 3 m ceiling. -/
theorem pad_last_stop {Y : Fin 16 → ℝ} {g g3 t : ℝ} (hg : 0 ≤ g) (hg3 : 0 ≤ g3) (ht : 0 ≤ t)
    (hsurf : ∀ i, Y i ≤ tol i 0 g) (h3 : ∀ i, Y i ≤ tol i 3 g3) (i : Fin 16) :
    flow (kk i) (q 3) t (Y i) ≤ tol i 0 g ∧ flow (kk i) (q 3) t (Y i) ≤ tol i 3 g3 := by
  have hq0 : q 3 ≤ tol i 0 g := by
    have hb := bC_pos i; have hb1 := bC_le_one i; have ha := aC_nonneg i
    have : Pa 0 ≤ Pa 0 / bC i := by
      rw [le_div_iff₀ hb]; unfold Pa; nlinarith
    unfold tol q; unfold Pa at *; nlinarith
  exact ⟨flow_le_of (kk_pos i).le ht (hsurf i) hq0,
    flow_le_of (kk_pos i).le ht (h3 i) (q_le_tol i (by norm_num) hg3)⟩

end Marsh.P16
