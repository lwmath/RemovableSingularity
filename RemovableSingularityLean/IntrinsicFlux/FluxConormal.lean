/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Outward conormals and the two traces at a tie

§5. Normalize the difference of the two tangential
gradients. It annihilates the tangent directions of the tie set and
points out of the region where the first branch is smaller. Each
unit direction contributes half the norm of the jump to the flux.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature NormedSpace
open scoped RealInnerProductSpace

local notation "D" => fderiv ℝ

theorem flux_conormal {e₁ e₂ : E3} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (hne : e₁ ≠ e₂) :
    let ν := NormedSpace.normalize (e₁ - e₂)
    ‖ν‖ = 1 ∧ ‖-ν‖ = 1 ∧
      ⟪e₁,ν⟫ = ‖e₁ - e₂‖ / 2 ∧ ⟪e₂,-ν⟫ = ‖e₁ - e₂‖ / 2 ∧
      ∀ b₁ b₂ : ℝ, ⟪b₁ • e₁,ν⟫ + ⟪b₂ • e₂,-ν⟫ = (b₁ + b₂) / 2 * ‖e₁ - e₂‖ := by
  intro ν
  have hn : ‖ν‖ = 1 := norm_normalize (sub_ne_zero.mpr hne)
  have he : ‖e₁ - e₂‖⁻¹ * (‖e₁ - e₂‖ ^ 2 / 2) = ‖e₁ - e₂‖ / 2 := by
    rw [← mul_div_assoc,sq,← mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr hne)),one_mul]
  have ha : ⟪e₁,ν⟫ = ‖e₁ - e₂‖ / 2 := by
    unfold ν
    rw [NormedSpace.normalize,real_inner_smul_right,← he]
    congr 1
    rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,h₁,h₂]
    ring
  have hb : ⟪e₂,-ν⟫ = ‖e₁ - e₂‖ / 2 := by
    unfold ν
    rw [inner_neg_right,NormedSpace.normalize,real_inner_smul_right,← mul_neg,← he]
    congr 1
    rw [inner_sub_right,real_inner_comm e₁ e₂,real_inner_self_eq_norm_sq,norm_sub_sq_real,h₁,h₂]
    ring
  refine ⟨hn,(norm_neg _).trans hn,ha,hb,?_⟩
  intro b₁ b₂
  rw [real_inner_smul_left,real_inner_smul_left,ha,hb]
  ring

theorem flux_conormal_tie {S : Set E3} {x : E3} {u₁ u₂ : E3 → ℝ}
    (hs : embedded_surface S) (hx : x ∈ S)
    (h₁ : DifferentiableAt ℝ u₁ x) (h₂ : DifferentiableAt ℝ u₂ x)
    (he : u₁ x = u₂ x) (hne : gapBaseGradient S u₁ x ≠ gapBaseGradient S u₂ x) :
    let w := gapBaseGradient S u₁ x - gapBaseGradient S u₂ x
    let ν := NormedSpace.normalize w
    ν ∈ tangentConeAt ℝ S x ∧
      (∀ v ∈ tangentConeAt ℝ {z ∈ S | u₁ z = u₂ z} x, ⟪ν,v⟫ = 0) ∧
      D (u₁ - u₂) x ν = ‖w‖ ∧
      ∀ γ : ℝ → E3, γ 0 = x → HasDerivAt γ ν 0 → ∀ᶠ t in 𝓝[>] 0, u₂ (γ t) < u₁ (γ t) := by
  intro w ν
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨g,hg⟩ := hs x hx
  obtain ⟨_,hn,_,ho⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have ht (v : E3) : v ∈ tangentConeAt ℝ S x ↔ ⟪gapLocalNormal g x,v⟫ = 0 := by
    rw [gap_tangentConeAt_eq hx hg hn (fun z => (ho z).mp),SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
  have hu {u : E3 → ℝ} (hd : DifferentiableAt ℝ u x) :
      ⟪gapLocalNormal g x,gapBaseGradient S u x⟫ = 0 := by
    rw [higher_gradient_local hs hx hg hd,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hn,one_pow,mul_one,sub_self]
  have hm : ν ∈ tangentConeAt ℝ S x := by
    unfold ν w
    rw [ht,NormedSpace.normalize,real_inner_smul_right,inner_sub_right,hu h₁,hu h₂]
    simp
  have hd (v) (hv : v ∈ tangentConeAt ℝ S x) : D (u₁ - u₂) x v = ⟪w,v⟫ := by
    unfold w
    rw [fderiv_sub h₁ h₂,sub_apply,higher_gradient_local hs hx hg h₁,
      higher_gradient_local hs hx hg h₂]
    simp only [inner_sub_left,real_inner_smul_left,(ht v).mp hv,inner_gradient_left,
      mul_zero,sub_zero]
  have hp : D (u₁ - u₂) x ν = ‖w‖ := by
    rw [hd ν hm]
    unfold ν
    rw [NormedSpace.normalize,real_inner_smul_right,real_inner_self_eq_norm_sq,sq,
      ← mul_assoc,inv_mul_cancel₀ hw.ne',one_mul]
  refine ⟨hm,?_,hp,?_⟩
  · intro v hv
    let T := {z ∈ S | u₁ z = u₂ z}
    have hz : (u₁ - u₂) =ᶠ[𝓝[T] x] Function.const E3 (0 : ℝ) :=
      Filter.Eventually.mono (show ∀ᶠ z in 𝓝[T] x, z ∈ T from self_mem_nhdsWithin)
        fun _ hz => sub_eq_zero.mpr hz.2
    have hz' : HasFDerivWithinAt (u₁ - u₂) (0 : E3 →L[ℝ] ℝ) T x :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).hasFDerivWithinAt.congr_of_eventuallyEq
        hz (sub_eq_zero.mpr he)
    have h := (h₁.sub h₂).hasFDerivAt.hasFDerivWithinAt.unique_on hz' hv
    unfold ν
    rw [NormedSpace.normalize,real_inner_smul_left,
      ← hd v (tangentConeAt_mono (sep_subset _ _) hv),h,zero_apply,mul_zero]
  intro γ hγ hγ'
  have h := (h₁.sub h₂).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ' hγ.symm
  rw [hp] at h
  filter_upwards [h.tendsto_slope_zero_right.eventually (lt_mem_nhds hw),
    self_mem_nhdsWithin] with t hlt ht'
  simp only [zero_add,Function.comp_apply,Pi.sub_apply,hγ,he,sub_self,sub_zero,smul_eq_mul] at hlt
  exact sub_pos.mp (pos_of_mul_pos_right hlt (inv_nonneg.mpr (mem_Ioi.mp ht').le))

end RemovableSingularityLean.IntrinsicFlux
