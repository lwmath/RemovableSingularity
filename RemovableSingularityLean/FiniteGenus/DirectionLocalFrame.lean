/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionDisks
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# A local orthonormal frame for the comparison disks

Reflect a fixed frame about the line bisecting the initial normal and
the normalized moving direction. Near the initial normal the bisector
is nonzero, so the reflection varies smoothly in operator norm.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Filter Topology Submodule NormedSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A local family of isometric frames for the planes orthogonal to the moving normal. -/
theorem direction_local_frame {n : E3} (hn : ‖n‖ = 1) :
    ∃ i : E3 → (Plane →L[ℝ] E3), ContDiffAt ℝ 1 i n ∧
      ∀ᶠ d in 𝓝 n, ∃ j : Plane →ₗᵢ[ℝ] E3, i d = j.toContinuousLinearMap ∧
        ∀ w, ⟪normalize d, w⟫ = 0 ↔ ∃ z, j z = w := by
  obtain ⟨j, hj⟩ := direction_frame hn
  have hn₀ := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  let b := fun d : E3 => n + normalize d
  let R := fun d => (ℝ ∙ b d).reflection
  let i := fun d => ((R d).toLinearIsometry.comp j).toContinuousLinearMap
  refine ⟨i, ?_, ?_⟩
  · have hc : ContDiffAt ℝ 1 (normalize : E3 → E3) n :=
      ((contDiffAt_norm ℝ hn₀).inv (norm_ne_zero_iff.mpr hn₀)).smul contDiffAt_id
    have hb : ContDiffAt ℝ 1 b n := contDiffAt_const.add hc
    have hb₀ : b n ≠ 0 := by
      unfold b
      rw [normalize_eq_self_of_norm_eq_one hn, ← two_smul ℝ]
      exact smul_ne_zero two_ne_zero hn₀
    let P := fun d => (innerSL ℝ (b d)).smulRight ((‖b d‖ ^ 2)⁻¹ • b d)
    have hP : ContDiffAt ℝ 1 P n :=
      ((innerSL ℝ : E3 →L[ℝ] E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp n hb).smulRight
        (((hb.norm_sq ℝ).inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hb₀))).smul hb)
    have hi : i = fun d => (P d + P d - ContinuousLinearMap.id ℝ E3).comp
        j.toContinuousLinearMap := by
      funext d
      apply ContinuousLinearMap.ext
      intro z
      change R d (j z) = P d (j z) + P d (j z) - j z
      unfold R P
      rw [reflection_singleton_apply, two_smul]
      simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        RCLike.ofReal_real_eq_id, id_eq, div_eq_mul_inv, mul_smul]
    rw [hi]
    exact ((hP.add hP).sub contDiffAt_const).clm_comp contDiffAt_const
  · filter_upwards [continuousAt_id.eventually_ne hn₀] with d hd
    change d ≠ 0 at hd
    have hR : R d n = normalize d := by
      have h := reflection_sub (v := n) (w := -normalize d)
        (by rw [hn, norm_neg, norm_normalize hd])
      rw [sub_neg_eq_add, reflection_orthogonal_apply] at h
      exact neg_injective h
    refine ⟨(R d).toLinearIsometry.comp j, rfl, ?_⟩
    intro w
    obtain ⟨v, rfl⟩ := (R d).surjective w
    rw [← hR, (R d).inner_map_map, hj]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, congrArg (R d) hz⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, (R d).injective hz⟩

end RemovableSingularityLean.FiniteGenus
