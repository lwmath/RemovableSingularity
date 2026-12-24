/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxApproximation
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Control on a frame orbit by the angular derivative

§5. Compare covectors at different directions in the same
tangent plane using only the bound for the angular derivative. The
full derivative bound, which can depend on σ, does not enter.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ

theorem flux_angular_deriv_at {B : Data → Cov} (hb : ContDiff ℝ ∞ B)
    (p : Data) (s : ℝ) :
    HasDerivAt (fun t => B (fluxOrbit p t)) (fluxAngularD B (fluxOrbit p s)) s := by
  have hc : ContDiff ℝ ∞ (fun t => B (fluxOrbit p t)) :=
    hb.comp (flux_orbit_smooth.comp (contDiff_const.prodMk contDiff_id))
  have hd := (hc.differentiable (by simp) s).hasDerivAt
  have h : HasDerivAt (fun t => B (fluxOrbit p (s+t)))
      (deriv (fun t => B (fluxOrbit p t)) s) 0 :=
    HasDerivAt.comp_const_add (f := fun t => B (fluxOrbit p t)) s 0 (by rwa [add_zero])
  have he : fluxAngularD B (fluxOrbit p s) = deriv (fun t => B (fluxOrbit p t)) s := by
    simp only [fluxAngularD,flux_orbit_add]
    exact h.deriv
  rw [he]
  exact hd

theorem flux_angular_lipschitz {B : Data → Cov} {M : ℝ}
    (hb : ContDiff ℝ ∞ B) (hM : ∀ q ∈ fluxFrames, ‖fluxAngularD B q‖ ≤ M)
    {p : Data} (hp : p ∈ fluxFrames) (t : ℝ) :
    ‖B p - B (fluxOrbit p t)‖ ≤ M * |t| := by
  have h (s) := flux_angular_deriv_at hb p s
  have hd (s) : ‖deriv (fun t => B (fluxOrbit p t)) s‖ ≤ M := by
    rw [(h s).deriv]
    exact hM _ (flux_orbit_mem hp s)
  have he : fluxOrbit p 0 = p := Prod.ext rfl (flux_rotate_zero p.2)
  have hbound := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (h s).differentiableAt) (fun s _ => hd s) (mem_univ t) (mem_univ 0)
  rw [he,zero_sub,norm_neg,Real.norm_eq_abs] at hbound
  exact hbound

end RemovableSingularityLean.IntrinsicFlux
