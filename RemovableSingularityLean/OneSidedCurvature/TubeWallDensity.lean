/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SLFlux
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The differential of the physical graph density

§4. Keep the physical base coordinates for the two
graphs. The first differential in the slope direction has a minus
sign because the area vector is the vertical vector minus the
horizontal gradient.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric InnerProductSpace LocalGeometry RemovalCriteria
open scoped ContDiff RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Jet" => Plane × ℝ × Plane
local notation "Ω" => ball (0 : E3) 1
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The covector field multiplying the gradient of a test function. -/
@[expose] noncomputable def wallFlux (G : Jet → ℝ) (u : Plane → ℝ) (y : Plane) :
    Plane →L[ℝ] ℝ :=
  (fderiv ℝ G (y,u y,gradient u y)).comp
    ((ContinuousLinearMap.inr ℝ Plane (ℝ × Plane)).comp (ContinuousLinearMap.inr ℝ ℝ Plane))

/-- Divergence in the two orthonormal coordinates. -/
@[expose] noncomputable def wallDiv (X : Plane → Plane →L[ℝ] ℝ) (y : Plane) : ℝ :=
  ∑ j, fderiv ℝ (fun z => X z (basis j)) y (basis j)

open ContinuousLinearMap in
theorem tube_wall_density {F : E3 → E3 → ℝ} {n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {y : Plane} {s : ℝ} {p : Plane}
    (hf : ContDiffAt ℝ 3 (Function.uncurry F) (i y + s • n,n - i p)) :
    let G := fun j : Jet => F (i j.1 + j.2.1 • n) (n - i j.2.2)
    let A := fderiv ℝ (Function.uncurry F) (i y + s • n,n - i p)
    ContDiffAt ℝ 2 G (y,s,p) ∧ fderiv ℝ G (y,s,p) (0,1,0) = A (n,0) ∧
      ∀ v, fderiv ℝ G (y,s,p) (0,0,v) = A (0,-i v) := by
  intro G A
  let X := fst ℝ Plane (ℝ × Plane)
  let Y := snd ℝ Plane (ℝ × Plane)
  let D : Jet →L[ℝ] E3 × E3 :=
    (i.toContinuousLinearMap.comp X + ((fst ℝ ℝ Plane).comp Y).smulRight n).prod
      (-(i.toContinuousLinearMap.comp ((snd ℝ ℝ Plane).comp Y)))
  let T := fun j : Jet => (i j.1 + j.2.1 • n,n - i j.2.2)
  have he : T = fun z => (0,n) + D z := by
    funext z
    change (_, n - i z.2.2) = (0 + (i z.1 + z.2.1 • n), n + -i z.2.2)
    rw [zero_add,sub_eq_add_neg]
  have hc : ContDiffAt ℝ 2 T (y,s,p) := by
    rw [he]
    exact contDiffAt_const.add D.contDiff.contDiffAt
  have hd : HasFDerivAt T D (y,s,p) := by
    rw [he]
    exact D.hasFDerivAt.const_add (0,n)
  have hf' : ContDiffAt ℝ 2 (Function.uncurry F) (T (y,s,p)) := hf.of_le (by decide)
  have hu : fderiv ℝ G (y,s,p) = A.comp D :=
    ((hf'.differentiableAt (by decide)).hasFDerivAt.comp (y,s,p) hd).fderiv
  refine ⟨hf'.comp (y,s,p) hc,?_,?_⟩
  · rw [hu,comp_apply]
    change A (i 0 + (1 : ℝ) • n,-i 0) = _
    rw [map_zero,zero_add,one_smul,neg_zero]
  · intro v
    rw [hu,comp_apply]
    change A (i 0 + (0 : ℝ) • n,-i v) = _
    rw [map_zero,zero_smul,zero_add]

theorem wallFlux_smooth {u : Plane → ℝ} {y : Plane} {G : Jet → ℝ}
    (hu : ContDiffAt ℝ 2 u y) (hg : ContDiffAt ℝ 2 G (y,u y,gradient u y)) :
    ContDiffAt ℝ 1 (wallFlux G u) y := by
  have hp : ContDiffAt ℝ 1 (gradient u) y :=
    (toDual ℝ Plane).symm.toContinuousLinearMap.contDiff.contDiffAt.comp y
      (hu.fderiv_right (m := 1) (by decide))
  have hj : ContDiffAt ℝ 1 (fun z => (z,u z,gradient u z)) y :=
    contDiffAt_id.prodMk ((hu.of_le (by decide)).prodMk hp)
  exact ((hg.fderiv_right (m := 1) (by decide)).comp y hj).clm_comp contDiffAt_const


end RemovableSingularityLean.OneSidedCurvature
