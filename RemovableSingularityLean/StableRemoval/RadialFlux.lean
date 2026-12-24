/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialApproximation
public import RemovableSingularityLean.StableRemoval.RadialCost
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Divergence and Stokes errors for the last weight

§7. The radial divergence contains the normal trace with
its sign. The exterior derivative is written with the derivative of
the covector and the first derivative of the normal. Its integral
is taken in the radial measure, hence the factor r².
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory Asymptotics
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux Weights
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => radialMeasure
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)

/-- The weighted density f²(D_R a − a r h tr A). -/
@[expose] noncomputable def radialDrift (S : Set E3) (N e : E3 → E3) (a f : E3 → ℝ)
    (x : E3) : ℝ :=
  let E := fluxOrientedFrame (N x) (e x)
  f x^2 * (⟪gapBaseGradient S a x,svProj (N x) x⟫ -
    a x * ⟪x,N x⟫ * ∑ i, ⟪E i,svShape S N x (E i)⟫)

/-- The density of d(f²γ² B dn) in the radial measure. -/
@[expose] noncomputable def radialStokes (S : Set E3) (N e : E3 → E3)
    (f : E3 → ℝ) (B : Data → Cov) (x : E3) : ℝ :=
  let b := fun y => (f y^2 * radialSpeed N y^2) •
    B ((0,N y),fluxOrientedFrame (N y) (e y))
  let v := tubeCross (N x) (e x)
  let d := fderivWithin ℝ b S x
  ‖x‖^2 * (d (e x) (svShape S N x v) - d v (svShape S N x (e x)))

private theorem radial_flux_point {f r κ g J c w θ : ℝ}
    (ht : 0 < θ) (hw : 0 ≤ w) (hj : |J| ≤ c + w * (f^2 * (r*κ))) :
    θ * |J| ≤ θ*c + w*(θ^2*f^2 + (r^2*g^2 + f^2*r^2*κ^2)) := by
  refine (mul_le_mul_of_nonneg_left hj ht.le).trans ?_
  rw [mul_add,mul_left_comm θ w]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hw
  linarith only [sq_nonneg (r*g),sq_nonneg (θ*f - f*r*κ),sq_nonneg (θ*f),sq_nonneg (f*r*κ)]

theorem radial_flux_error {S : Set E3} {N : E3 → E3} {f J : E3 → ℝ} {D A θ w : ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hl : ∃ K, LipschitzOnWith K f S) (hk : HasCompactSupport (S.domRestrict f))
    (ht : 0 < θ) (ht' : θ ≤ 1) (hw : 0 ≤ w)
    (hm : (∫ x in S, f x^2 ∂μ) = 1)
    (hE : (∫ x in S, ‖x‖^2 * ‖gapBaseGradient S f x‖^2 +
      f x^2 * ‖x‖^2 * gapBaseCurvature S x^2 ∂μ) ≤ A * θ^2)
    (hi : IntegrableOn J S μ) (hc' : IntegrableOn (radialCost S N f) S μ)
    (hj : ∀ᵐ x ∂(μ).restrict S, |J x| ≤ D * radialCost S N f x +
      w * (f x^2 * (‖x‖ * gapBaseCurvature S x))) :
    |∫ x in S, J x ∂μ| ≤ D * (∫ x in S, radialCost S N f x ∂μ) + (1+|A|)*w*θ := by
  obtain ⟨hiM,_,hiE,_⟩ := full_turn_tilt hs hp (isOpen_ball.sdiff isClosed_singleton)
    (fun h => h.2 rfl) hc hn hl hk ht.le ht'
  have hu := integral_mono_ae (hi.abs.const_mul θ)
    (((hc'.const_mul D).const_mul θ).add (((hiM.const_mul (θ^2)).add hiE).const_mul w)) (by
      filter_upwards [hj] with x hx
      exact radial_flux_point (g := ‖gapBaseGradient S f x‖) ht hw hx)
  rw [integral_const_mul,integral_add' ((hc'.const_mul D).const_mul θ)
    (((hiM.const_mul (θ^2)).add hiE).const_mul w),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_add' (hiM.const_mul (θ^2)) hiE,integral_const_mul,hm] at hu
  refine abs_integral_le_integral_abs.trans ?_
  apply le_of_mul_le_mul_left _ ht
  have he := hE.trans (mul_le_mul_of_nonneg_right (le_abs_self A) (sq_nonneg _))
  linarith only [hu,mul_le_mul_of_nonneg_left he hw]

end RemovableSingularityLean.StableRemoval
