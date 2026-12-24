/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowJacobi
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Regularity of the radial coordinate through an ambient retraction

§2 and §5. The time coordinate gains one derivative from
the velocity formula. The position composed with the local inverse
is a C² retraction even though the inverse itself is only C¹.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

open Filter Topology
open scoped RealInnerProductSpace ContDiff
local notation "Q" => ℝ × ℝ

variable {X V : Q → E3} {G : E3 → Q} {x : E3}

theorem flux_time_deriv (hg : DifferentiableAt ℝ G x)
    (hx : DifferentiableAt ℝ X (G x))
    (hm : ∀ w, ⟪V (G x),fderiv ℝ X (G x) w⟫ = w.1) (w : E3) :
    fderiv ℝ (fun y => (G y).1) x w = ⟪V (G x),fderiv ℝ (X ∘ G) x w⟫ := by
  rw [hg.hasFDerivAt.fst.fderiv, (hx.hasFDerivAt.comp x hg.hasFDerivAt).fderiv]
  exact (hm (fderiv ℝ G x w)).symm

theorem flux_time_regular (hg : ContDiffAt ℝ 1 G x)
    (hy : ContDiffAt ℝ 2 (fun y => X (G y)) x)
    (hv : ContDiffAt ℝ 1 V (G x))
    (hm : ∀ᶠ q in 𝓝 (G x), DifferentiableAt ℝ X q ∧ ∀ w, ⟪V q,fderiv ℝ X q w⟫ = w.1) :
    ContDiffAt ℝ 2 (fun y => (G y).1) x := by
  let Y := fun y => X (G y)
  let L := fun y => (innerSL ℝ (V (G y))).comp (fderiv ℝ Y y)
  have hc : ContDiffAt ℝ 1 L x :=
    ((innerSL ℝ (E := E3)).contDiff.contDiffAt.comp x (hv.comp x hg)).clm_comp
      (hy.fderiv_right (by norm_num))
  refine (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr ⟨L,?_,hc⟩
  have he : ∀ᶠ y in 𝓝 x, HasFDerivAt (fun z => (G z).1) (L y) y := by
    filter_upwards [hg.eventually (by simp), hg.continuousAt.eventually hm] with y hg' h
    have hd := hg'.differentiableAt one_ne_zero
    have hL : fderiv ℝ (fun z => (G z).1) y = L y :=
      ContinuousLinearMap.ext (flux_time_deriv hd h.1 h.2)
    rw [← hL]
    exact hd.fst.hasFDerivAt
  exact ⟨_,he,fun _ h => h⟩

end RemovableSingularityLean.IntrinsicFlux
