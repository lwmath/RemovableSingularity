/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVShape
public import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
public import RemovableSingularityLean.LocalGeometry.LogGapGeometricField
import RemovableSingularityLean.IntrinsicFlux.FluxNormalBound
import RemovableSingularityLean.RemovalCriteria.GrowthRadialTest
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The radial divergence in the full turn

§7. Differentiate the squared test divided by
the squared distance. One of the two copies of the squared radial tilt
absorbs the trace term. The free positive parameter in Young's inequality
will be the small parameter in the energy bound.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Filter Topology LocalGeometry IntrinsicFlux RemovalCriteria
open scoped RealInnerProductSpace ContDiff

variable {S : Set E3} {N : E3 → E3} {x v n : E3}

/-- Control the derivative of the prescribed normal on any unit tangent,
including a choice at a critical point of the radius. -/
theorem full_turn_normal_bound (hs : embedded_surface S) (hx : x ∈ S)
    (hc : ContinuousOn N S) (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y))
    (hv : ‖v‖ = 1) (ht : ⟪N x,v⟫ = 0) :
    ‖svShape S N x v‖ ≤ gapBaseCurvature S x := by
  obtain ⟨g,hg,he⟩ := flux_normal_chart hs hx (hc x hx)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using hn y hy)
  have he' := he.self_of_nhdsWithin hx
  rw [he'] at ht
  obtain ⟨hd,h₀,_,hperp⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have ht' : v ∈ tangentConeAt ℝ S x := by
    rw [gap_tangentConeAt_eq hx hg h₀ (fun z => (hperp z).mp), SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact ht
  have hp : svProj (N x) v = v := by
    change v - ⟪N x,v⟫ • N x = v
    rw [he', ht, zero_smul, sub_zero]
  have hD := hd.differentiableAt one_ne_zero
  rw [svShape, ContinuousLinearMap.comp_apply, hp, he.fderivWithin_eq_of_mem hx,
    (hD.differentiableWithinAt (s := S)).hasFDerivWithinAt.unique_on
      hD.hasFDerivAt.hasFDerivWithinAt ht']
  exact flux_normal_bound hs hx hg ht hv

/-- The trace in an arbitrary orthonormal tangent frame. -/
theorem full_turn_trace_bound (hs : embedded_surface S) (hx : x ∈ S)
    (hc : ContinuousOn N S) (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y))
    {e : Fin 2 → E3} (he : Orthonormal ℝ e) (ht : ∀ i, ⟪N x,e i⟫ = 0) :
    |∑ i, ⟪e i,svShape S N x (e i)⟫| ≤ 2 * gapBaseCurvature S x := by
  have h (i) : |⟪e i,svShape S N x (e i)⟫| ≤ gapBaseCurvature S x := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [he.1 i, one_mul]
    exact full_turn_normal_bound hs hx hc hn (he.1 i) (ht i)
  rw [Fin.sum_univ_two, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (h 0) (h 1))

private theorem full_turn_div_algebra {r : ℝ} (hr : 0 < r) (a t b z c : ℝ) :
    c * ((-2 * z ^ 2 / r ^ 2) * (r ^ 2 - a ^ 2) + 2 * z * b) +
        c * z ^ 2 * (2 - t * a) =
      c * (2 * z * b + z ^ 2 * (2 * (a / r) ^ 2 - t * a)) := by
  field_simp
  ring

/-- The radial test identity, with the sign convention A = dn. -/
theorem full_turn_divergence {f : E3 → ℝ} (hx : x ≠ 0) (hf : ContDiff ℝ 1 f)
    (n : E3) (t : ℝ) :
    let u := fun y => ‖y‖ ^ (-2 : ℝ) * f y ^ 2
    ⟪x,svProj n (gradient u x)⟫ + u x * (2 - t * ⟪x,n⟫) =
      ‖x‖ ^ (-2 : ℝ) * (2 * f x * ⟪x,svProj n (gradient f x)⟫ +
        f x ^ 2 * (2 * (⟪x,n⟫ / ‖x‖) ^ 2 - t * ⟪x,n⟫)) := by
  intro u
  have h := growth_radial_test hx hf 0
  rw [zero_sub] at h
  have hp : ⟪x,svProj n x⟫ = ‖x‖ ^ 2 - ⟪x,n⟫ ^ 2 := by
    change ⟪x,x - ⟪n,x⟫ • n⟫ = _
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
      real_inner_comm x n, sq ⟪x,n⟫]
  unfold u
  rw [h, map_smul, map_add, map_smul, map_smul, real_inner_smul_right,
    inner_add_right, real_inner_smul_right, real_inner_smul_right, hp]
  exact full_turn_div_algebra (norm_pos_iff.mpr hx) _ _ _ _ _

private theorem full_turn_trace_absorb {r t κ : ℝ} (hr : 0 < r) (ht : |t| ≤ 2 * κ) (a : ℝ) :
    t * a ≤ (a / r) ^ 2 + r ^ 2 * κ ^ 2 := by
  calc
    _ ≤ |t| * |a| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ 2 * κ * |a| := mul_le_mul_of_nonneg_right ht (abs_nonneg _)
    _ = 2 * (r * κ) * |a / r| := by rw [abs_div, abs_of_pos hr]; field_simp
    _ ≤ _ := by
      linarith only [sq_nonneg (r * κ - |a / r|), sq_abs (a / r)]

private theorem full_turn_test_absorb (θ z : ℝ) (x g : E3) :
    -(2 * θ * z * ⟪x,g⟫) ≤ ‖x‖ ^ 2 * ‖g‖ ^ 2 + θ ^ 2 * z ^ 2 := by
  calc
    _ ≤ |2 * θ * z * ⟪x,g⟫| := neg_le_abs _
    _ = 2 * |θ * z| * |⟪x,g⟫| := by
      rw [mul_assoc 2 θ z, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    _ ≤ 2 * |θ * z| * (‖x‖ * ‖g‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
    _ ≤ _ := by
      linarith only [sq_nonneg (|θ * z| - ‖x‖ * ‖g‖), sq_abs (θ * z)]

/-- Pointwise estimate before integration, with the radial area density
factored out of the three terms. -/
theorem full_turn_point {θ t κ : ℝ} (hx : x ≠ 0) (ht : |t| ≤ 2 * κ)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (n g : E3) (z : ℝ) :
    θ * (z ^ 2 * (⟪x,n⟫ / ‖x‖) ^ 2) ≤
      θ * (2 * z * ⟪x,g⟫ + z ^ 2 * (2 * (⟪x,n⟫ / ‖x‖) ^ 2 - t * ⟪x,n⟫)) +
        (‖x‖ ^ 2 * ‖g‖ ^ 2 + z ^ 2 * ‖x‖ ^ 2 * κ ^ 2) + θ ^ 2 * z ^ 2 := by
  have h := full_turn_trace_absorb (norm_pos_iff.mpr hx) ht ⟪x,n⟫
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hθ (sq_nonneg z)),
    full_turn_test_absorb θ z x g,
    mul_le_mul_of_nonneg_right hθ' (show 0 ≤ z ^ 2 * ‖x‖ ^ 2 * κ ^ 2 by positivity)]

end RemovableSingularityLean.StableRemoval
