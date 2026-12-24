/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialRegular
public import RemovableSingularityLean.StableRemoval.RadialSubstitution
public import RemovableSingularityLean.Weights.BandRaise
import RemovableSingularityLean.Weights.BandRadialProjection
import RemovableSingularityLean.OneSidedCurvature.TubeLocalShape
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Module

/-!
# Logarithmic derivative of the last weight

§7. The radial part of the logarithmic derivative
of the weight cancels the subtraction in the definition of Z.
Both identities hold for either choice of the normal.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux Weights
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
open Real


@[expose] noncomputable def radialGamma (F : E3 → E3 → ℝ) (S : Set E3)
    (N e : E3 → E3) (W : E3 → ℝ) (θ : ℝ) (x : E3) : E3 :=
  bandZ S W θ x + θ • radialX F S N e x

/-- The factor b is the reciprocal square root of the total mass. -/
@[expose] noncomputable def radialLastTest (F : E3 → E3 → ℝ) (N e : E3 → E3)
    (W χ : E3 → ℝ) (θ b : ℝ) (x : E3) : ℝ :=
  b * χ x * (√(W x) * exp (θ * radialG F N e x / 2))

theorem radial_gamma (F : E3 → E3 → ℝ) {S : Set E3} {N : E3 → E3}
    (e : E3 → E3) (W : E3 → ℝ) (θ : ℝ) (hs : embedded_surface S)
    (hc : ContinuousOn N S) (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y))
    {x : E3} (hx : x ∈ S) (hx₀ : 0 < ‖x‖) :
    let Γ := radialGamma F S N e W θ
    ⟪N x,Γ x⟫ = 0 ∧
    Γ x = ‖x‖ • gapBaseGradient S (fun z => log (W z)) x +
      θ • (‖x‖ • gapBaseGradient S (radialG F N e) x) := by
  intro Γ
  obtain ⟨g,hg,hN⟩ := flux_normal_chart hs hx (hc x hx)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using hn y hy)
  have he := hN.self_of_nhdsWithin hx
  have ht (φ : E3 → ℝ) : ⟪N x,gapBaseGradient S φ x⟫ = 0 := by
    have hu := tube_proj_tangent (hn x hx).1 (gradientWithin φ S x)
    rw [gapBaseGradient,NormedSpace.normalize_eq_self_of_norm_eq_one (norm_gapBaseNormal hs hx)]
    rcases tube_local_shape hs hx hg with h | h
    · rw [h.1,← he]; exact hu
    rw [h.1,← he,gapTangentialGradient_neg]
    exact hu
  have hr : bandR S x = ‖x‖⁻¹ • svProj (N x) x := by
    rw [band_radial_projection hs hx hx₀,map_smul]
    rcases tube_local_shape hs hx hg with h | h
    · rw [h.1,← he]
    rw [h.1,← he]
    change ‖x‖⁻¹ • (x - ⟪-N x,x⟫ • -N x) = _
    rw [inner_neg_left,neg_smul,smul_neg,neg_neg]
    rfl
  have hΓ : Γ x = ‖x‖ • gapBaseGradient S (fun z => log (W z)) x +
      θ • (‖x‖ • gapBaseGradient S (radialG F N e) x) := by
    unfold Γ radialGamma bandZ radialX
    rw [hr,smul_add,← add_assoc,sub_add_cancel]
  exact ⟨by simp only [hΓ,inner_add_right,real_inner_smul_right,ht,mul_zero,add_zero],hΓ⟩

end RemovableSingularityLean.StableRemoval
