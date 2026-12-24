/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeFrameTangent
public import RemovableSingularityLean.OneSidedCurvature.TubeFrameScale
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.NormNum

/-!
# A centered graph in the ambient ball

§6. Rescale the tangent disk at the capped radius with no
normal translation. The center remains at height zero.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_ambient_disk {T Ω : Set E3} {c : E3} {R : ℝ}
    (hT : embedded_surface T) (hp : proper_in T Ω) (hc : c ∈ T) (hR : 0 < R) :
    let σ := cappedRadius T R c
    let a := σ / 2048
    closedBall c σ ⊆ Ω →
    ∃ (e : E3) (i : Plane →ₗᵢ[ℝ] E3) (u : Plane → ℝ),
      ‖e‖ = 1 ∧ (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) ∧ tubeWallUnit T c e a i u ∧ u 0 = 0 := by
  intro σ a hΩ
  have hσ : σ ∈ Ioc (0 : ℝ) 1 :=
    ⟨cappedRadius_pos hT hR hc,(cappedRadius_le_reciprocal hc R).trans
      (div_le_self zero_le_one (le_add_of_nonneg_right (gapBaseCurvature_nonneg T c)))⟩
  let e := gapBaseNormal T c c
  obtain ⟨he,i,f,hi,hf0,_,hf⟩ :=
    tube_frame_tangent (e := e) hT hp hc hR hσ le_rfl hΩ (Or.inl rfl)
  obtain ⟨hu,_⟩ := tube_frame_scale (u := f) (c := c) (t := 0)
    hT hσ.1 (by norm_num : (0 : ℝ) < 1 / 2048) he hi (by norm_num : (1 : ℝ) / 32 ≤ 2)
    (fun z hz => (hf z hz).1) (fun z hz => (hf z hz).2.1)
    (fun z hz => by simpa only [zero_smul,add_zero] using (hf z hz).2.2.2)
  rw [mul_one_div] at hu
  exact ⟨e,i,_,he,hi,hu,by simp [hf0]⟩

end RemovableSingularityLean.OneSidedCurvature
