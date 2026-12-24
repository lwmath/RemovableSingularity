/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteFlowEnergy
public import RemovableSingularityLean.LocalGeometry.ChartIntegrand
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import RemovableSingularityLean.RemovalCriteria.WhiteChartFlow
import RemovableSingularityLean.LocalGeometry.ChartFlow
import RemovableSingularityLean.LocalGeometry.ChartEnergy

/-!
# Transporting a given flow energy to chart coordinates

§2. Push the original field through the
chart and conjugate its actual flow. The chart energy identity
holds on the same time interval for the original function of time,
before any differentiation.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Bundle RemovalCriteria
open scoped ContDiff Manifold Bundle

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}
  [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]
  {S W : Set N}

/-- The coordinate field has the prescribed inverse differential and
realizes the very same measured energy on the coordinate surface. -/
theorem nc_chart_flow {X : (x : N) → TangentSpace I₃ x} {a : ℝ → ℝ}
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (hG : elliptic_integrand G)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (ho : IsOpen W) (hk : IsCompact (closure W)) (hw : closure W ⊆ e.source)
    (hXW : closure {x | X x ≠ 0} ⊆ W) (ha : whiteFlowEnergy G S W X a) :
    ∃ P : E3 → E3, ContDiff ℝ 1 P ∧ tsupport P ⊆ e '' W ∧
      (∀ y ∈ e.target, mfderiv I₃ I₃ e.symm y (P y) = X (e.symm y)) ∧
      whiteFlowEnergy (N := E3) (fun y v => chartIntegrand e G (y,v))
        (e '' (S ∩ e.source)) (e '' W) P a := by
  obtain ⟨P,hP,hPW,hPX⟩ := white_chart_field he hX hk hw hXW
  refine ⟨P,contMDiff_vectorSpace_iff_contDiff.mp hP,hPW,hPX,?_⟩
  have hd : e.MDifferentiable I₃ I₃ :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have hXP (x) (hx : x ∈ e.source) : mfderiv I₃ I₃ e x (X x) = P (e x) := by
    have h (y) (hy : y ∈ e.target) :
        mfderiv I₃ I₃ e (e.symm y) (X (e.symm y)) = P y := by
      rw [← hPX y hy]
      exact DFunLike.congr_fun (hd.comp_symm_deriv hy) (P y)
    have hv := congrArg (fun z : N => (mfderiv I₃ I₃ e z (X z) : E3)) (e.left_inv hx)
    exact hv.symm.trans (h (e x) (e.map_source hx))
  have hW : W ⊆ e.source := subset_closure.trans hw
  have ht := (image_mono hW).trans e.mapsTo.image_subset
  obtain ⟨δ,Φ,hδ,h₀,hf,hE⟩ := ha
  obtain ⟨Ψ,h₀',hg,him⟩ := exists_chart_variation_flow he hX
    (hXW.trans hW) (hPW.trans ht) hXP h₀ hf
  refine ⟨δ,Ψ,hδ,h₀',hg,?_⟩
  intro t htime
  rw [him t htime S]
  apply chart_has_energy (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he) hG ht
    (e.isOpen_image_of_subset_source ho hW).measurableSet
  have hw' : e.symm '' (e '' W) = W := e.toPartialEquiv.symm_image_image_of_subset_source hW
  rw [hw']
  exact hE t htime

end RemovableSingularityLean.LocalGeometry
