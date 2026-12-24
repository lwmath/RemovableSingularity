/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphBounds
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Common time for trajectories of smooth graph sprays

§2. A compact set of initial states admits a common positive
radius inside the position and velocity region. Divide this radius by the
uniform spray bound to get the time in both directions. Each spray has its
own Lipschitz constant on each closed ball.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Metric Set ODE
open scoped NNReal ContDiff

/-- Retain the confinement of the Picard fixed point when passing to the ODE. -/
private theorem exists_integralCurveOn_closedBall
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {v : ℝ → F → F} {a b : ℝ} {t₀ : Icc a b} {x : F} {δ C M : ℝ≥0}
    (h : IsPicardLindelof v t₀ x δ 0 C M) :
    ∃ z : ℝ → F, z t₀ = x ∧ IsIntegralCurveOn z v (Icc a b) ∧
      MapsTo z (Icc a b) (closedBall x δ) := by
  have hx : x ∈ closedBall x ((0 : ℝ≥0) : ℝ) := mem_closedBall_self le_rfl
  obtain ⟨z, hz⟩ := FunSpace.exists_isFixedPt_next h hx
  have heq (t : ℝ) (ht : t ∈ Icc a b) : z.compProj t = picard v t₀ x z.compProj t :=
    (FunSpace.compProj_of_mem ht).trans ((FunSpace.isFixedPt_next_iff h hx).mp hz ⟨t, ht⟩)
  have hm : MapsTo z.compProj (Icc a b) (closedBall x δ) :=
    fun _ _ => z.compProj_mem_closedBall h.mul_max_le
  refine ⟨z.compProj, (heq t₀ t₀.2).trans picard_apply₀, ?_, hm⟩
  intro t ht
  exact (hasDerivWithinAt_picard_Icc t₀.2 h.continuousOn_uncurry
    z.continuous_compProj.continuousOn (fun _ hs => hm hs) x ht).congr_of_mem heq ht

/-- The same closed time interval works for every smooth approximant and
every initial state in the compact set. -/
theorem exists_graph_trajectories {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℕ → E → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) {K L : Set E} {C : ℝ}
    (hC : 1 ≤ C) (h : ∀ i, GraphBounds C K L (f i)) {S : Set (E × E)}
    (hs : IsCompact S) (hsub : S ⊆ interior (K ×ˢ L)) :
    ∃ T : ℝ, 0 < T ∧ ∀ i, ∀ x ∈ S, ∃ z : ℝ → E × E, z 0 = x ∧
      IsIntegralCurveOn z (fun _ => graphSpray (f i)) (Icc (-T) T) ∧
      MapsTo z (Icc (-T) T) (K ×ˢ L) := by
  obtain ⟨δ, hδ, hinc⟩ := hs.exists_cthickening_subset_open isOpen_interior hsub
  have hpos := zero_lt_one.trans_le hC
  let T := δ / C
  have hT : 0 < T := div_pos hδ hpos
  let t₀ : Icc (-T) T := ⟨0, neg_nonpos.mpr hT.le, hT.le⟩
  refine ⟨T, hT, ?_⟩
  intro i x hx
  have hball : closedBall x δ ⊆ K ×ˢ L :=
    (closedBall_subset_cthickening hx δ).trans (hinc.trans interior_subset)
  obtain ⟨M, hM⟩ := (contDiff_graphSpray (hf i)).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall x δ) (isCompact_closedBall x δ)
  have hpl : IsPicardLindelof (fun _ => graphSpray (f i)) t₀ x ⟨δ, hδ.le⟩ 0 ⟨C, hpos.le⟩ M := by
    refine .of_time_independent (fun y hy => (h i y (hball hy) 0 (by simp)).1) hM ?_
    change C * max (T - 0) (0 - -T) ≤ δ - 0
    rw [sub_zero, zero_sub, neg_neg, max_self, sub_zero, mul_div_cancel₀ _ hpos.ne']
  obtain ⟨z, hz, hsol, hm⟩ := exists_integralCurveOn_closedBall hpl
  exact ⟨z, hz, hsol, hm.mono_right hball⟩

end RemovableSingularityLean.LocalGeometry
