/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.LocalGeometry.LogGapLocalNormal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Local regular equations covering the ambient domain

§2. Relative closedness gives a neighborhood disjoint from the
surface at every point of the domain outside the surface. There an
affine function with positive value and unit gradient at the center
provides a regular defining equation on a smaller neighborhood.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff Manifold

variable {S U : Set E3} {x : E3}

private theorem ts_equation_off (hx : x ∉ closure S) :
    ∃ f : E3 → ℝ, defines_surface_at 2 f S x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one 0
  let L : E3 →L[ℝ] ℝ := innerSL ℝ e
  let f := fun y => 1 + L (y - x)
  have hc : ContDiff ℝ 2 f :=
    contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))
  have hd : HasFDerivAt f L x :=
    (L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).const_add 1
  refine ⟨f, contMDiffAt_iff_contDiffAt.mpr hc.contDiffAt, ?_, ?_⟩
  · intro hz
    rw [mfderiv_eq_fderiv, hd.fderiv] at hz
    have h : ⟪e,e⟫ = 0 := DFunLike.congr_fun hz e
    simp [he] at h
  · have hne : f x ≠ 0 := by simp [f]
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx,
      hc.continuous.continuousAt.eventually_ne hne] with y hy hy'
    exact iff_of_false (fun h => hy (subset_closure h)) hy'

/-- Regular equations and their unit gradients are available on an
open neighborhood of each point, including points away from S. -/
theorem ts_chart (hs : embedded_surface S) (hp : proper_in S U) (hx : x ∈ U) :
    ∃ (f : E3 → ℝ) (V : Set E3), IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V,
      defines_surface_at 2 f S y ∧ ContDiffAt ℝ 1 (gapLocalNormal f) y ∧
        ‖gapLocalNormal f y‖ = 1 ∧ ∀ v, fderiv ℝ f y v = 0 ↔ ⟪gapLocalNormal f y,v⟫ = 0 := by
  have h : ∃ f, defines_surface_at 2 f S x := by
    by_cases h : x ∈ closure S
    · exact hs x (hp.2 ⟨h,hx⟩)
    · exact ts_equation_off h
  obtain ⟨f,hf⟩ := h
  obtain ⟨V,hV,ho,hxV⟩ := mem_nhds_iff.mp (gap_local_normal_eventually hf)
  refine ⟨f,V,ho,hxV,?_⟩
  intro y hy
  obtain ⟨hc,hn,he,ht⟩ := hV hy
  exact ⟨he,hc,hn,ht⟩

end RemovableSingularityLean.LocalGeometry
