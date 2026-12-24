/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPrimitiveAngular
import Mathlib.Tactic.Linarith

/-!
# Error in the differentiated angular primitive

§5. Subtracting the circle mean of the approximant
costs at most one more copy of the approximation error because
the target covector has zero mean on every positive frame orbit.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ

local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "U" => ball (0 : E3) 1

/-- Angular derivative of the ambient covector along the positive rotation. -/
@[expose] noncomputable def fluxAngularD (B : Data → Cov) (p : Data) : Cov :=
  deriv (fun t => B (fluxOrbit p t)) 0

theorem flux_angular_D_eq {A : Data → Cov} (ha : Continuous A) (p : Data) :
    fluxAngularD (fluxPrimitive A) p = A p - fluxOrbitMean A p := by
  have he : fluxOrbit p 0 = p := Prod.ext rfl (flux_rotate_zero p.2)
  exact ((flux_primitive_angular ha p).1 0).deriv.trans (by rw [he])

theorem flux_angular_D_error {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {A : Data → Cov} (ha : Continuous A) {ε : ℝ}
    (hε : ∀ q ∈ fluxFrames, ‖A q - (fluxLFrame F q).toContinuousLinearMap‖ ≤ ε)
    {x n b : E3} (hx : x ∈ K) (hn : ‖n‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪n,b⟫ = 0) :
    let p : Data := ((x,n),fluxOrientedFrame n b)
    ‖fluxAngularD (fluxPrimitive A) p - (fluxLFrame F p).toContinuousLinearMap‖ ≤ 2 * ε := by
  intro p
  let L := fun q => (fluxLFrame F q).toContinuousLinearMap
  obtain ⟨he,ht⟩ := flux_oriented_frame hn hb ho
  have hp : p ∈ fluxFrames := flux_frames_mem hx hn he ht
  have hc : Continuous (fun t => L (fluxOrbit p t)) :=
    (flux_L_continuous hl hf hell).comp_continuous (flux_orbit_continuous p)
      (flux_orbit_mem hp)
  have hz : (∫ t in (0 : ℝ)..2*π, L (fluxOrbit p t)) = 0 :=
    flux_L_frame_mean hl hf hell hx hn hb ho
  have hm : ‖fluxOrbitMean A p‖ ≤ ε := by
    have hc' : Continuous (fun t => A (fluxOrbit p t)) := ha.comp (flux_orbit_continuous p)
    have h := flux_circle_bound (f := fun t => A (fluxOrbit p t) - L (fluxOrbit p t))
      (fun t _ => hε _ (flux_orbit_mem hp t))
    rw [intervalIntegral.integral_sub (hc'.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      hz,sub_zero] at h
    exact h
  rw [flux_angular_D_eq ha,sub_right_comm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hε p hp) hm)

end RemovableSingularityLean.IntrinsicFlux
