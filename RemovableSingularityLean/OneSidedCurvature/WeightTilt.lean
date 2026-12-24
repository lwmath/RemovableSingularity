/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
public import RemovableSingularityLean.RemovalCriteria.LeafBarrier
public import Mathlib.LinearAlgebra.CrossProduct
import RemovableSingularityLean.OneSidedCurvature.MassGradient
import RemovableSingularityLean.OneSidedCurvature.MassCutGradient
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tilt relative to a reference graph

§4. The upward normal is obtained by
normalizing the ambient gradient of the vertical height. The norm of
its tangent projection is the sine of the angle between the normals,
independent of the choice of local surface normal.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set LocalGeometry RemovalCriteria InnerProductSpace WithLp Matrix
open scoped RealInnerProductSpace ContDiff Manifold

/-- Sine of the angle between the surface and reference graph normals. -/
@[expose] noncomputable def tubeTilt (S : Set E3) (e : E3) (w : E3 → ℝ) (x : E3) : ℝ :=
  ‖gapBaseGradient S (graphHeight e w) x‖ / ‖gradient (graphHeight e w) x‖

variable {S : Set E3} {e x : E3} {w : E3 → ℝ}

private theorem graph_height_gradient_lower (he : ‖e‖ = 1)
    (hd : DifferentiableAt ℝ (graphHeight e w) x) :
    1 ≤ ‖gradient (graphHeight e w) x‖ := by
  have h := abs_real_inner_le_norm (gradient (graphHeight e w) x) e
  rw [inner_gradient_left, leaf_axial_derivative (graphHeight_translate he w) hd, abs_one,
    he, mul_one] at h
  exact h

/-- Graph height, gradient length and upward unit normal. The graphing
function on the horizontal plane is extended by vertical translation. -/
theorem graph_height_reference_normal (he : ‖e‖ = 1)
    (hd : DifferentiableAt ℝ (graphHeight e w) x) :
    let ξ := gradient (fun y => w (y - ⟪e,y⟫ • e)) x
    let h := graphHeight e w
    let N₀ := leafNormal h x
    ⟪e,ξ⟫ = 0 ∧ gradient h x = e - ξ ∧
      ‖gradient h x‖ = Real.sqrt (1 + ‖ξ‖ ^ 2) ∧ ‖N₀‖ = 1 ∧
      gradient h x = ‖gradient h x‖ • N₀ := by
  intro ξ h N₀
  have hξ : gradient h x = e - ξ := by
    have hu : (fun y => w (y - ⟪e,y⟫ • e)) = (innerSL ℝ e) - h := by
      funext y
      change w _ = ⟪e,y⟫ - (⟪e,y⟫ - w _)
      rw [sub_sub_cancel]
    apply (toDual ℝ E3).injective
    rw [map_sub, show ξ = gradient (fun y => w (y - ⟪e,y⟫ • e)) x from rfl, hu,
      toDual_gradient, toDual_gradient, ((innerSL ℝ e).hasFDerivAt.sub hd.hasFDerivAt).fderiv,
      show (toDual ℝ E3) e = innerSL ℝ e from rfl, sub_sub_cancel]
  have hv : ⟪gradient h x,e⟫ = 1 := by
    rw [inner_gradient_left, leaf_axial_derivative (graphHeight_translate he w) hd]
  rw [hξ, inner_sub_left, real_inner_self_eq_norm_sq, he, one_pow] at hv
  have ho : ⟪e,ξ⟫ = 0 := by rw [real_inner_comm]; linarith only [hv]
  have hp : 0 < ‖gradient h x‖ := zero_lt_one.trans_le (graph_height_gradient_lower he hd)
  refine ⟨ho,hξ,?_,?_,?_⟩
  · rw [← Real.sqrt_sq (norm_nonneg (gradient h x)), hξ, norm_sub_sq_real, he, ho,
      one_pow, mul_zero, sub_zero]
  · rw [show N₀ = ‖gradient h x‖⁻¹ • gradient h x from rfl,
      norm_smul_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  · rw [show N₀ = ‖gradient h x‖⁻¹ • gradient h x from rfl, smul_inv_smul₀ hp.ne']

private theorem projection_norm_eq_cross {n : E3} (hn : ‖n‖ = 1) (v : E3) :
    ‖v - ⟪n,v⟫ • n‖ = ‖toLp 2 (ofLp n ⨯₃ ofLp v)‖ := by
  have h : ‖toLp 2 (ofLp n ⨯₃ ofLp v)‖ ^ 2 = ‖n‖ ^ 2 * ‖v‖ ^ 2 - ⟪v,n⟫ ^ 2 := by
    simp_rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, cross_dot_cross, dotProduct_comm (ofLp v) (ofLp n), sq]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [h, norm_sub_sq_real, norm_smul, hn, Real.norm_eq_abs, mul_one, sq_abs,
    real_inner_smul_right, real_inner_comm n v]
  ring

/-- Any unit normal to a local defining equation gives the same tilt.
Both the orthogonal projection and vector product formulas hold. -/
theorem tubeTilt_eq_normal {g : E3 → ℝ} {n : E3}
    (hs : embedded_surface S) (hx : x ∈ S) (hg : defines_surface_at 2 g S x)
    (hn : ‖n‖ = 1) (ho : ∀ v, fderiv ℝ g x v = 0 → ⟪n,v⟫ = 0)
    (hd : DifferentiableAt ℝ (graphHeight e w) x) :
    let N₀ := leafNormal (graphHeight e w) x
    tubeTilt S e w x = ‖N₀ - ⟪n,N₀⟫ • n‖ ∧
      tubeTilt S e w x = ‖toLp 2 (ofLp n ⨯₃ ofLp N₀)‖ := by
  intro N₀
  obtain ⟨_, hm, _, hr⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have he : gapLocalNormal g x = n ∨ gapLocalNormal g x = -n := by
    have hg' : defines_surface_at 1 g S x := ⟨hg.1.of_le (by norm_num), hg.2⟩
    apply hg'.normal_eq_or_eq_neg hg' hx (ν := n) (η := gapLocalNormal g x)
    · exact norm_tangentSpace_vectorSpace.trans hn
    · exact norm_tangentSpace_vectorSpace.trans hm
    · rw [mfderiv_eq_fderiv]
      exact ho
    · rw [mfderiv_eq_fderiv]
      exact fun v => (hr v).mp
  let a := gradient (graphHeight e w) x
  have hp : gapBaseGradient S (graphHeight e w) x = a - ⟪n,a⟫ • n := by
    rw [higher_gradient_local hs hx hg hd]
    rcases he with h|h
    · rw [h]
    · rw [h, inner_neg_left, neg_smul, smul_neg, neg_neg]
  suffices hh : tubeTilt S e w x = ‖N₀ - ⟪n,N₀⟫ • n‖ from
    ⟨hh, hh.trans (projection_norm_eq_cross hn N₀)⟩
  rw [tubeTilt, hp, show N₀ = ‖a‖⁻¹ • a from rfl, real_inner_smul_right, ← smul_smul,
    ← smul_sub, norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), div_eq_inv_mul]

/-- The height shift preserves the tangential gradient. For a graph of
slope at most one, the gradient is bounded by twice the tilt. -/
theorem weight_tilt (hs : embedded_surface S) (he : ‖e‖ = 1)
    (hw : ∀ x ∈ S, ContDiffAt ℝ 2 w (x - ⟪e,x⟫ • e))
    (hl : ∀ x ∈ S, ‖fderiv ℝ w (x - ⟪e,x⟫ • e)‖ ≤ 1) (τ : ℝ) :
    let H := fun x => graphHeight e w x + τ
    ContinuousOn (tubeTilt S e w) S ∧ (∀ x ∈ S, tubeTilt S e w x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ S, ContDiffAt ℝ 1 H x) ∧
      ∀ x ∈ S, ‖gapBaseGradient S H x‖ ≤ 2 * tubeTilt S e w x := by
  intro H
  let h := graphHeight e w
  have hc (x) (hx : x ∈ S) : ContDiffAt ℝ 1 h x ∧ ‖gradient h x‖ ≤ 2 := by
    obtain ⟨hd,hb,_⟩ := graphHeight_jet_bounds he (hw x hx) (hl x hx) le_rfl
    exact ⟨hd.of_le (by norm_num), ((toDual ℝ E3).symm.norm_map _).trans_le hb⟩
  have hd (x) (hx : x ∈ S) := (hc x hx).1.differentiableAt one_ne_zero
  have hp (x) (hx : x ∈ S) : 0 < ‖gradient h x‖ :=
    zero_lt_one.trans_le (graph_height_gradient_lower he (hd x hx))
  have hg (x) (hx : x ∈ S) : ‖gradient h x‖ * tubeTilt S e w x =
      ‖gapBaseGradient S h x‖ := mul_div_cancel₀ _ (hp x hx).ne'
  have hnn (x) : 0 ≤ tubeTilt S e w x := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hH (x) (hx : x ∈ S) : ContDiffAt ℝ 1 H x := (hc x hx).1.add contDiffAt_const
  refine ⟨?_,?_,hH,?_⟩
  · have hnum := mass_gradient_continuous (w := h) hs (Subset.refl S)
      (fun x hx => (hc x hx).1.contDiffWithinAt)
    have hden : ContinuousOn (fun x => ‖gradient h x‖) S := by
      intro x hx
      have hh := (hc x hx).1.continuousAt_fderiv one_ne_zero
      exact ((toDual ℝ E3).symm.continuous.continuousAt.comp hh).norm.continuousWithinAt
    exact hnum.div hden (fun x hx => (hp x hx).ne')
  · intro x hx
    refine ⟨hnn x, (div_le_one (hp x hx)).mpr ?_⟩
    exact (mass_cut_gradient hs hx (hd x hx)).trans_eq ((toDual ℝ E3).symm.norm_map _).symm
  intro x hx
  obtain ⟨g,hg'⟩ := hs x hx
  have ha : gradient H x = gradient h x := by
    rw [gradient, gradient, show H = (fun y => h y + τ) from rfl, fderiv_add_const]
  have heq : gapBaseGradient S H x = gapBaseGradient S h x := by
    rw [higher_gradient_local hs hx hg' ((hH x hx).differentiableAt one_ne_zero),
      higher_gradient_local hs hx hg' (hd x hx), ha]
  rw [heq, ← hg x hx]
  exact mul_le_mul_of_nonneg_right (hc x hx).2 (hnn x)

end RemovableSingularityLean.OneSidedCurvature
