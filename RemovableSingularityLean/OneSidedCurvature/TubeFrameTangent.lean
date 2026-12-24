/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeTangentDisk

/-!
# Tangent disk in the prescribed orientation

§6. Keep the small slope at either choice of unit normal.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set LocalGeometry
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "s₀" => (1 / 2048 : ℝ)

theorem tube_frame_tangent {T Ω : Set E3} {c e : E3} {R ρ : ℝ}
    (hT : embedded_surface T) (hp : proper_in T Ω) (hc : c ∈ T)
    (hR : 0 < R) (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hr : ρ ≤ cappedRadius T R c)
    (hΩ : closedBall c ρ ⊆ Ω)
    (he : e = gapBaseNormal T c c ∨ e = -gapBaseNormal T c c) :
    ‖e‖ = 1 ∧ ∃ (i : Plane →ₗᵢ[ℝ] E3) (u : Plane → ℝ),
      (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) ∧ u 0 = 0 ∧ fderiv ℝ u 0 = 0 ∧
      ∀ z ∈ ball 0 s₀, ContDiffAt ℝ 2 u z ∧ ‖fderiv ℝ u z‖ ≤ 1 / 32 ∧
        ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ 54 ∧ c + ρ • (i z + u z • e) ∈ T := by
  obtain ⟨hn,i,v,hi,hv0,hdv,hv⟩ := tube_tangent_disk hT hp hc hR hρ hr hΩ
  have he' : ‖e‖ = 1 := by rcases he with rfl | rfl <;> simp only [norm_neg,hn]
  have hi' (w) : ⟪e,w⟫ = 0 ↔ ∃ z, i z = w := by
    rcases he with rfl | rfl <;> simp only [inner_neg_left,neg_eq_zero,hi]
  refine ⟨he',i,?_⟩
  rcases he with rfl | rfl
  · exact ⟨v,hi',hv0,hdv,hv⟩
  refine ⟨-v,hi',by simp [hv0],by simp [fderiv_neg,hdv],?_⟩
  intro z hz
  obtain ⟨hw,h₁,h₂,hm⟩ := hv z hz
  refine ⟨hw.neg,?_,?_,?_⟩
  · simpa only [fderiv_neg,Pi.neg_apply,norm_neg] using h₁
  · have hv' : fderiv ℝ (-v) = -fderiv ℝ v := by
      funext x
      rw [fderiv_neg,Pi.neg_apply]
    rw [hv',fderiv_neg]
    exact (norm_neg (fderiv ℝ (fderiv ℝ v) z)).le.trans h₂
  · simpa only [Pi.neg_apply,neg_smul,smul_neg,neg_neg] using hm

end RemovableSingularityLean.OneSidedCurvature
