/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallInterior
import RemovableSingularityLean.RemovalCriteria.WhiteLift

/-!
# Pulling a physical graph back to the unit ball

§2 and §6. Relative openness pulls back by the dilation.
The continuous projection onto the parameter plane restricts the
pulled-back graph to the smaller open disk.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology RemovalCriteria
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_fixed_pullback {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {a s r : ℝ} (ha : 0 < a) (hs : 0 < s) (hr : r ≤ 1)
    (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : tubeWallUnit T c e a i u)
    (hb : ∀ z ∈ ball 0 r, ‖s • (i z + u z • e)‖ < 1) :
    let S := ((fun y : E3 => c + (a / s) • y) ⁻¹' T) ∩ ball 0 1
    let g := fun z => s • (i z + u z • e)
    ∀ z ∈ ball 0 r, g z ∈ S ∧ g '' ball 0 r ∈ 𝓝[S] (g z) := by
  intro S g z hz
  let A := fun y : E3 => c + (a / s) • y
  let f := fun w => c + a • (i w + u w • e)
  have hAg (w) : A (g w) = f w := by
    simp only [A,g,f,← mul_smul,div_mul_cancel₀ _ hs.ne']
  have hA : Function.Injective A := by
    intro x y h
    exact smul_right_injective _ (div_pos ha hs).ne' (add_left_cancel h)
  obtain ⟨hm,ho⟩ := hu.2.2 z (ball_subset_ball hr hz)
  refine ⟨⟨show A (g z) ∈ T by rw [hAg]; exact hm,mem_ball_zero_iff.mpr (hb z hz)⟩,?_⟩
  let P := i.toContinuousLinearMap.adjoint
  let Q := fun y : E3 => s⁻¹ • P y
  have hPi (w) : P (i w) = w := DFunLike.congr_fun i.adjoint_comp_self w
  have hPe : P e = 0 := by
    apply i.injective
    rw [white_projection_split he hi,map_zero,real_inner_self_eq_norm_sq,he,one_pow,one_smul,sub_self]
  have hQg (w) : Q (g w) = w := by
    simp only [Q,g,map_smul,map_add,hPi,hPe,smul_zero,add_zero,inv_smul_smul₀ hs.ne']
  have hc : Continuous A := continuous_const.add (continuous_id.const_smul (a / s))
  have ht : Tendsto A (𝓝[S] (g z)) (𝓝[T] (f z)) := by
    rw [← hAg]
    exact hc.continuousAt.continuousWithinAt.tendsto_nhdsWithin (fun _ hy => hy.1)
  have hQ : Continuous Q := P.continuous.const_smul s⁻¹
  have hq : Q ⁻¹' ball 0 r ∈ 𝓝[S] (g z) := by
    apply mem_nhdsWithin_of_mem_nhds
    exact (isOpen_ball.preimage hQ).mem_nhds (show Q (g z) ∈ ball 0 r by rwa [hQg])
  filter_upwards [ht ho,hq] with y hy hy'
  obtain ⟨w,_,hw⟩ := hy
  have heq : g w = y := hA ((hAg w).trans hw)
  exact ⟨w,by simpa only [mem_preimage,← heq,hQg] using hy',heq⟩

end RemovableSingularityLean.OneSidedCurvature
