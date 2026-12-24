/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapAmbientDensity
public import RemovableSingularityLean.LocalGeometry.LogGapTangentialShape

/-!
# A common linear functional on overlapping positive charts

§2. Extend the tangent slope by orthogonal projection. The
first variation at either endpoint then acts on scalar values and
ambient gradients, independently of the orthonormal chart frame.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

/-- The extension is constant in the normal component of the slope. -/
@[expose] noncomputable def gapSurfaceDensity (G : Space × Space → ℝ)
    (S : Set Space) (d : Space → Space) (y : Space) (q : ℝ × Space) : ℝ :=
  let n := NormedSpace.normalize (d y)
  gapAmbientDensity G y n (gapTangentialShape S d y).toLinearMap
    (q.1, q.2 - ⟪n, q.2⟫ • n)

/-- Value and tangential differential of a surface test. -/
@[expose] noncomputable def gapSurfaceJet (S : Set Space) (d : Space → Space)
    (f : Space → ℝ) (y : Space) : ℝ × Space :=
  (f y, gapTangentialGradient S (NormedSpace.normalize (d y)) f y)

/-- Subtract the endpoint first derivatives at a positive displacement. -/
@[expose] noncomputable def gapSurfaceVariation (G : Space × Space → ℝ)
    (S : Set Space) (d : Space → Space) (y : Space) : ℝ × Space →L[ℝ] ℝ :=
  let L := gapSurfaceDensity G S d y
  fderiv ℝ L (gapSurfaceJet S d (fun z => ‖d z‖) y) - fderiv ℝ L 0

variable {i : Plane →ₗᵢ[ℝ] Space} {n : Space}

private theorem gap_frame_projection (hn : ‖n‖ = 1) (hi : ∀ v, ⟪n, i v⟫ = 0)
    (u : Space) : i (i.toLinearMap.adjoint u) = u - ⟪n, u⟫ • n := by
  have ht : u - ⟪n, u⟫ • n ∈ i.toContinuousLinearMap.range := by
    rw [gap_frame_range hn hi, Submodule.mem_orthogonal_singleton_iff_inner_right,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, sub_self]
  obtain ⟨v, hv⟩ := ht
  change i v = _ at hv
  rw [← hv]
  apply congrArg i
  apply ext_inner_right ℝ
  intro w
  rw [LinearMap.adjoint_inner_left, ← i.inner_map_map v w, hv, inner_sub_left,
    real_inner_smul_left, hi w, mul_zero, sub_zero]
  rfl

variable {S : Set Space} {d : Space → Space} {y : Space} {A : Shape}

/-- Recover the extended surface density by precomposing the chart
density with the adjoint of the frame. -/
theorem gapSurfaceDensity_eq (G : Space × Space → ℝ)
    (hn : ‖NormedSpace.normalize (d y)‖ = 1)
    (hi : ∀ v, ⟪NormedSpace.normalize (d y), i v⟫ = 0)
    (hd : ∀ v, gapTangentialShape S d y (i v) = i (A.toEuclideanLin v)) :
    let n := NormedSpace.normalize (d y)
    let L := fun q : ℝ × Plane =>
      G (y + q.1 • n, (1 + q.1 • A).det • n - i (gapFrameCofactor (1 + q.1 • A) q.2))
    let J := (ContinuousLinearMap.id ℝ ℝ).prodMap i.toLinearMap.adjoint.toContinuousLinearMap
    gapSurfaceDensity G S d y = L ∘ J := by
  intro n L J
  funext q
  unfold gapSurfaceDensity
  dsimp only
  rw [← gap_frame_projection hn hi]
  exact gapAmbientDensity_frame (D := (gapTangentialShape S d y).toLinearMap)
    G y hn hi (gapTangentialShape_normal hn) hd q.1 _

/-- Precomposition by the frame adjoint keeps the directional value
at any tangent jet and any tangent perturbation. -/
theorem gap_frame_fderiv {F : ℝ × Plane → ℝ} {H : ℝ × Space → ℝ}
    (h : H = F ∘ (ContinuousLinearMap.id ℝ ℝ).prodMap i.toLinearMap.adjoint.toContinuousLinearMap)
    {z : ℝ} {v : Plane} (hf : DifferentiableAt ℝ F (z, v)) (t : ℝ) (w : Plane) :
    fderiv ℝ H (z, i v) (t, i w) = fderiv ℝ F (z, v) (t, w) := by
  let J := (ContinuousLinearMap.id ℝ ℝ).prodMap i.toLinearMap.adjoint.toContinuousLinearMap
  have hj (a : ℝ) (u : Plane) : J (a, i u) = (a, u) :=
    Prod.ext rfl (DFunLike.congr_fun i.adjoint_comp_self' u)
  have hc : DifferentiableAt ℝ F (J (z, i v)) := by rwa [hj]
  change H = F ∘ J at h
  rw [h, fderiv_comp _ hc J.differentiableAt, J.fderiv, ContinuousLinearMap.comp_apply, hj, hj]

end RemovableSingularityLean.LocalGeometry
