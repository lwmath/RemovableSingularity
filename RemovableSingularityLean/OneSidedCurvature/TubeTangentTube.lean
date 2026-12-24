/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeTangentDisk
import RemovableSingularityLean.RemovalCriteria.WhiteLift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Placing the tube over either tangent frame

§6. The center is the origin of the normalized tangent
disk. Its graph and the entire tube fit inside the quarter ball
in the same coordinates.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "s₀" => (1 / 2048 : ℝ)

theorem tube_tangent_tube {T Ω : Set E3} {c e : E3} {R ρ : ℝ}
    (hT : embedded_surface T) (hp : proper_in T Ω) (hc : c ∈ T)
    (hR : 0 < R) (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hr : ρ ≤ cappedRadius T R c)
    (hΩ : closedBall c ρ ⊆ Ω)
    (he : e = gapBaseNormal T c c ∨ e = -gapBaseNormal T c c) :
    ‖e‖ = 1 ∧ ∃ (i : Plane →ₗᵢ[ℝ] E3) (u : Plane → ℝ),
      let P := i.toContinuousLinearMap.adjoint
      let f := fun y : E3 => c + ρ • y
      let U := {x : E3 | P x ∈ ball 0 s₀ ∧ |⟪e,x⟫ - u (P x)| < s₀}
      (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) ∧ u 0 = 0 ∧ fderiv ℝ u 0 = 0 ∧
      (∀ z ∈ ball 0 s₀, ContDiffAt ℝ 2 u z) ∧
      (∀ z ∈ ball 0 s₀, ‖fderiv ℝ u z‖ ≤ 1) ∧
      (∀ z ∈ ball 0 s₀, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ 54) ∧
      U ⊆ ball 0 (1/4) ∧ f '' U ⊆ Ω ∧
      f '' ((fun z => i z + u z • e) '' ball 0 s₀) ⊆ T := by
  obtain ⟨hn,i,v,hi,hv0,hdv,hv⟩ := tube_tangent_disk hT hp hc hR hρ hr hΩ
  have he' : ‖e‖ = 1 := by rcases he with rfl | rfl <;> simp only [norm_neg,hn]
  have hi' (w) : ⟪e,w⟫ = 0 ↔ ∃ z, i z = w := by
    rcases he with rfl | rfl <;> simp only [inner_neg_left,neg_eq_zero,hi]
  obtain ⟨u,h0,h0',h⟩ : ∃ u : Plane → ℝ, u 0 = 0 ∧ fderiv ℝ u 0 = 0 ∧
      ∀ z ∈ ball 0 s₀, ContDiffAt ℝ 2 u z ∧ ‖fderiv ℝ u z‖ ≤ 1 ∧
        ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ 54 ∧ c + ρ • (i z + u z • e) ∈ T := by
    rcases he with rfl | rfl
    · refine ⟨v,hv0,hdv,?_⟩
      intro z hz
      exact ⟨(hv z hz).1,(hv z hz).2.1.trans (by norm_num),(hv z hz).2.2⟩
    · refine ⟨-v,by simp [hv0],by simp [fderiv_neg,hdv],?_⟩
      intro z hz
      obtain ⟨hw,h₁,h₂,hm⟩ := hv z hz
      refine ⟨hw.neg,?_,?_,?_⟩
      · simpa only [fderiv_neg,Pi.neg_apply,norm_neg] using
          h₁.trans (by norm_num : (1:ℝ) / 32 ≤ 1)
      · have hv' : fderiv ℝ (-v) = -fderiv ℝ v := by
          funext x
          rw [fderiv_neg,Pi.neg_apply]
        rw [hv',fderiv_neg]
        exact (norm_neg (fderiv ℝ (fderiv ℝ v) z)).le.trans h₂
      · simpa only [Pi.neg_apply,neg_smul,smul_neg,neg_neg] using hm
  refine ⟨he',i,u,?_⟩
  intro P f U
  have hu : U ⊆ ball 0 (1/4) := by
    intro x hx
    have H := (convex_ball (0 : Plane) s₀).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (h z hz).1.differentiableAt (by decide)) (fun z hz => (h z hz).2.1)
      (mem_ball_self (by norm_num)) hx.1
    rw [h0,sub_zero,sub_zero,one_mul,Real.norm_eq_abs] at H
    have hs : i (P x) + ⟪e,x⟫ • e = x := by
      rw [show i (P x) = _ from white_projection_split he' hi' x,sub_add_cancel]
    have hb := norm_add_le (i (P x)) (⟪e,x⟫ • e)
    rw [hs,i.norm_map,norm_smul,he',mul_one,Real.norm_eq_abs] at hb
    apply mem_ball_zero_iff.mpr
    linarith only [hb,mem_ball_zero_iff.mp hx.1,hx.2,H,
      abs_sub_abs_le_abs_sub ⟪e,x⟫ (u (P x))]
  refine ⟨hi',h0,h0',fun z hz => (h z hz).1,fun z hz => (h z hz).2.1,
    fun z hz => (h z hz).2.2.1,hu,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    apply hΩ
    rw [mem_closedBall, show f x = c + ρ • x from rfl,dist_eq_norm,
      add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hρ.1.le]
    exact mul_le_of_le_one_right hρ.1.le
      ((mem_ball_zero_iff.mp (hu hx)).le.trans (by norm_num))
  · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact (h z hz).2.2.2

end RemovableSingularityLean.OneSidedCurvature
