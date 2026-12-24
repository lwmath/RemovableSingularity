/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphBasis
import RemovableSingularityLean.LocalGeometry.GraphApproximation
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# The radial derivative on a polar inverse branch

§2. For a polar map `F` with velocity `W`, the pairing of the velocity
with the differential of `F` extracts the radial component. On a C¹ inverse
branch `G` this identifies the differential of the radius with the metric
dual of the terminal velocity. This covector depends C¹ on the endpoint.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V : Set E} {u : E → ℝ} {F W : ℝ × ℝ → E} {G : E → ℝ × ℝ}

/-- The gradient in the graph metric is the terminal velocity. -/
theorem fderiv_polarRadius_apply (hv : IsOpen V) (hg : ContDiffOn ℝ 1 G V)
    (hi : ∀ x ∈ V, F (G x) = x) (hF : ∀ x ∈ V, DifferentiableAt ℝ F (G x))
    (hmetric : ∀ x ∈ V, ∀ v : ℝ × ℝ,
      graphMetric (fderiv ℝ u x) (W (G x)) (fderiv ℝ F (G x) v) = v.1)
    {x : E} (hx : x ∈ V) (v : E) :
    fderiv ℝ (fun y => (G y).1) x v = graphMetric (fderiv ℝ u x) (W (G x)) v := by
  have he : F ∘ G =ᶠ[𝓝 x] id := (hv.eventually_mem hx).mono hi
  have hdG := ((hg.contDiffAt (hv.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hd := ((hF x hx).hasFDerivAt.comp x hdG).congr_of_eventuallyEq he.symm
  have hv' : fderiv ℝ F (G x) (fderiv ℝ G x v) = v :=
    DFunLike.congr_fun (hd.unique (hasFDerivAt_id x)) v
  have hm := hmetric x hx (fderiv ℝ G x v)
  rw [hv'] at hm
  rw [hdG.fst.fderiv]
  exact hm.symm

/-- The radial coordinate gains a derivative from the velocity formula. -/
theorem contDiffOn_polarRadius (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hv : IsOpen V) (hs : V ⊆ U) (hg : ContDiffOn ℝ 1 G V)
    (hi : ∀ x ∈ V, F (G x) = x) (hW : ∀ x ∈ V, ContDiffAt ℝ 1 W (G x))
    (hF : ∀ x ∈ V, DifferentiableAt ℝ F (G x))
    (hmetric : ∀ x ∈ V, ∀ v : ℝ × ℝ,
      graphMetric (fderiv ℝ u x) (W (G x)) (fderiv ℝ F (G x) v) = v.1) :
    ContDiffOn ℝ 2 (fun x => (G x).1) V := by
  have hw : ContDiffOn ℝ 1 (fun x => W (G x)) V :=
    fun x hx => (hW x hx).comp_contDiffWithinAt x (hg x hx)
  have hm := ((contDiffOn_graphMetricForm_fderiv ho hu).mono hs).clm_apply hw
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hv).mpr
    ⟨hg.fst.differentiableOn one_ne_zero, by simp, hm.congr ?_⟩
  intro x hx
  exact ContinuousLinearMap.ext (fderiv_polarRadius_apply hv hg hi hF hmetric hx)

end RemovableSingularityLean.LocalGeometry
