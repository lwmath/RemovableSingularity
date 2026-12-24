/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowMatch
public import RemovableSingularityLean.LocalGeometry.PolarDirection
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# An angular parametrization of the entire unit tangent circle

§2 and §4. The tangent frame identifies the unit velocities
with the complex unit circle. Use the principal argument so the angle π
represents the one seam omitted on the open angular interval.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Phase" => Plane × Plane

open scoped Real

variable {S U : Set E3} {x : E3}

theorem mass_angle_frame (hs : embedded_surface S) (hp : proper_in S U)
    (ho : IsOpen U) (hx : x ∈ S) :
    ∃ a b : E3, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a, b⟫ = 0 ∧
      (∀ θ, MassTangent S x (rayDirection a b θ)) ∧
      (∀ θ, MassTangent S x (rayTransverse a b θ)) ∧
      InjOn (rayDirection a b) (Ioc (-π) π) ∧
      ∀ v, ‖v‖ = 1 → MassTangent S x v → ∃ θ ∈ Ioc (-π) π, rayDirection a b θ = v := by
  obtain ⟨c, hc, hcx, hu0⟩ := MassChart.exists_at hs hp ho hx
  obtain ⟨ha, he⟩ := c.coord_mem hc
  rw [show c.coord x = 0 by rw [MassChart.coord, hcx, sub_self]] at ha he
  have hd := (c.graph.2.1.contDiffAt (c.graph.1.mem_nhds ha)).differentiableAt (by decide)
  have heq (b : Plane) : fderiv ℝ c.X 0 b = c.i b := by
    rw [MassChart.X, fderiv_tangentGraph_apply _ _ _ hd, hu0, zero_apply, zero_smul, add_zero]
  let L : ℂ →ₗᵢ[ℝ] E3 := c.i.comp Complex.orthonormalBasisOneI.repr.toLinearIsometry
  have ht (w : ℂ) : MassTangent S x (L w) := by
    have hh := c.tangent ha (Complex.orthonormalBasisOneI.repr w)
    rw [he, heq] at hh
    exact hh
  have hdir (θ : ℝ) : rayDirection (L 1) (L Complex.I) θ =
      L (Complex.cos θ + Complex.sin θ * Complex.I) := by
    rw [rayDirection, ← map_smul, ← map_smul, ← map_add]
    simp only [Complex.real_smul, mul_one, Complex.ofReal_cos, Complex.ofReal_sin]
  refine ⟨L 1, L Complex.I, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [L.inner_map_map]
    change (Complex.I * (star (1 : ℂ))).re = 0
    simp
  · intro θ
    rw [hdir]
    exact ht _
  · intro θ
    rw [rayTransverse, ← map_smul, ← map_smul, ← map_add]
    exact ht _
  · intro θ hθ φ hφ hh
    rw [hdir, hdir] at hh
    exact (Complex.arg_cos_add_sin_mul_I hθ).symm.trans
      ((congrArg Complex.arg (L.injective hh)).trans (Complex.arg_cos_add_sin_mul_I hφ))
  · intro v hv htan
    let w := Complex.orthonormalBasisOneI.repr.symm (c.P v)
    have hL : L w = v := by
      have hh := c.velocity hc htan
      rw [show c.coord x = 0 by rw [MassChart.coord, hcx, sub_self], heq] at hh
      change c.i (Complex.orthonormalBasisOneI.repr w) = v
      rw [show Complex.orthonormalBasisOneI.repr w = c.P v from
        Complex.orthonormalBasisOneI.repr.apply_symm_apply _]
      exact hh
    have hw : ‖w‖ = 1 := by rw [← L.norm_map, hL, hv]
    refine ⟨w.arg, w.arg_mem_Ioc, ?_⟩
    have h := Complex.norm_mul_cos_add_sin_mul_I w
    rw [hw, Complex.ofReal_one, one_mul] at h
    rw [hdir, h, hL]

local notation "Q" => ℝ × ℝ
local notation "State" => E3 × E3

theorem MassFlowOn.angle_initial {a b : E3} {F : Q → State} {I : Set ℝ}
    (hF : MassFlowOn S F I) (ht : 0 ∈ I)
    (h0 : ∀ θ, F (0, θ) = (x, rayDirection a b θ)) (θ : ℝ) :
    fderiv ℝ F (0, θ) (0, 1) = (0, rayTransverse a b θ) := by
  have hd : HasDerivAt (rayDirection a b) (rayTransverse a b θ) θ :=
    ((Real.hasDerivAt_cos θ).smul_const a).add ((Real.hasDerivAt_sin θ).smul_const b)
  have he := ((hF 0 ht θ).2.differentiableAt one_ne_zero).hasFDerivAt
  have hp : HasDerivAt (fun s => ((0 : ℝ), s)) (0, 1) θ :=
    (hasDerivAt_const θ _).prodMk (hasDerivAt_id' θ)
  have hq : HasDerivAt (fun s => (x, rayDirection a b s)) (0, rayTransverse a b θ) θ :=
    (hasDerivAt_const θ _).prodMk hd
  exact (he.comp_hasDerivAt θ hp).unique (hq.congr_of_eventuallyEq (Eventually.of_forall h0))

end RemovableSingularityLean.OneSidedCurvature
