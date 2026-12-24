/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRayIdentity
public import RemovableSingularityLean.LocalGeometry.SVShape
import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Surface derivatives in the two polar directions

§5. Both columns of the differential
are tangent. The test derivative uses the tangential gradient, and
the angular derivative of the prescribed normal uses its own sign.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria NormedSpace
open scoped RealInnerProductSpace

local notation "Q" => ℝ × ℝ
local notation "D" => fderiv ℝ

theorem flux_surface_columns {S : Set E3} {X : Q → E3} {q : Q} {ν : E3 → E3} {f : E3 → ℝ}
    (hs : embedded_surface S) (hX : DifferentiableAt ℝ X q) (hm : ∀ᶠ z in 𝓝 q, X z ∈ S)
    (hν : ContinuousWithinAt ν S (X q) ∧ ∀ᶠ y in 𝓝[S] (X q), euclideanUnitNormal S y (ν y))
    (hf : DifferentiableWithinAt ℝ f S (X q)) :
    deriv (fun t => f (X (t,q.2))) q.1 = ⟪gapBaseGradient S f (X q), D X q (1,0)⟫ ∧
    D (ν ∘ X) q (0,1) = svShape S ν (X q) (D X q (0,1)) := by
  have hx := hm.self_of_nhds
  have ht {g : E3 → ℝ} (hg : defines_surface_at 2 g S (X q)) (w : Q) :
      ⟪gapLocalNormal g (X q), D X q w⟫ = 0 := by
    apply ((gap_local_normal_eventually hg).self_of_nhds.2.2.2 _).mp
    have hz : g ∘ X =ᶠ[𝓝 q] fun _ => (0 : ℝ) :=
      (hm.and (hX.continuousAt.eventually hg.2.2)).mono fun _ h => h.2.mp h.1
    have hc : ContDiffAt ℝ 2 g (X q) := hg.1.contDiffAt
    have hd := (hc.differentiableAt (by decide)).hasFDerivAt.comp q hX.hasFDerivAt
    have hzero := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) q).congr_of_eventuallyEq hz
    exact DFunLike.congr_fun (hd.unique hzero) w
  constructor
  · obtain ⟨g,hg,he⟩ := exists_tangent_equation hs hx
    have hline : HasDerivAt (fun t : ℝ => (t,q.2)) (1,0) q.1 :=
      (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
    have hdf := hf.hasFDerivWithinAt.comp_hasFDerivAt q hX.hasFDerivAt hm
    rw [gapBaseGradient,gapTangentialGradient,normalize_eq_self_of_norm_eq_one
      (norm_gapBaseNormal hs hx),he,inner_sub_left,real_inner_smul_left,ht hg,
      mul_zero,sub_zero,inner_gradientWithin_left]
    exact (hdf.comp_hasDerivAt q.1 (f := fun t : ℝ => (t,q.2)) hline).deriv
  obtain ⟨g,hg,he⟩ := flux_normal_chart hs hx hν.1 hν.2
  have hc := (gap_local_normal_eventually hg).self_of_nhds.1
  have hd : DifferentiableWithinAt ℝ ν S (X q) :=
    (hc.differentiableAt one_ne_zero).differentiableWithinAt.congr_of_eventuallyEq_of_mem he hx
  have hdn := hd.hasFDerivWithinAt.comp_hasFDerivAt q hX.hasFDerivAt hm
  have hp : svProj (ν (X q)) (D X q (0,1)) = D X q (0,1) := by
    change D X q (0,1) - ⟪ν (X q), D X q (0,1)⟫ • ν (X q) = D X q (0,1)
    rw [he.self_of_nhdsWithin hx,ht hg,zero_smul,sub_zero]
  rw [hdn.fderiv,ContinuousLinearMap.comp_apply,svShape,ContinuousLinearMap.comp_apply,hp]

end RemovableSingularityLean.IntrinsicFlux
