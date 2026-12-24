/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapBaseArea
public import RemovableSingularityLean.LocalGeometry.LogGapJacobian
public import RemovableSingularityLean.LocalGeometry.LogGapDensity
public import RemovableSingularityLean.LocalGeometry.LogGapEquation

/-!
# Anisotropic area of a normal graph

§1 and §2. Compute the integral of the
actual surface density on a compact regular patch relative to the induced
base measure. Membership in the full sheet is required on a neighborhood
of each parameter, including at the boundary of the compact set.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {X n : Plane → Space} {z : Plane → ℝ} {k : Set Plane}
  {G : Space × Space → ℝ} {i : Plane → Plane →ₗᵢ[ℝ] Space}
  {e : Plane → Plane ≃L[ℝ] Plane} {A : Plane → Shape}

/-- Change from the deformed patch to the base using the same frame
and gradient conversion as in the averaged equation. -/
theorem integral_gap_normal_graph {S : Set Space} {d : Space → ℝ}
    (hk : IsCompact k)
    (hG : ∀ (y v : Space) (r : ℝ), G (y, r • v) = |r| * G (y, v))
    (hX : ∀ x ∈ k, ContDiffAt ℝ 1 X x)
    (hn : ∀ x ∈ k, ContDiffAt ℝ 1 n x)
    (hunit : ∀ x ∈ k, ‖n x‖ = 1) (hi : ∀ x ∈ k, ∀ v, ⟪n x, i x v⟫ = 0)
    (hdX : ∀ x ∈ k, HasFDerivAt X ((i x).toContinuousLinearMap.comp
      (e x).toContinuousLinearMap) x)
    (hdn : ∀ x ∈ k, HasFDerivAt n ((i x).toContinuousLinearMap.comp
      ((Matrix.toEuclideanLin (A x)).toContinuousLinearMap.comp (e x).toContinuousLinearMap)) x)
    (hz : ∀ x ∈ k, ContDiffAt ℝ 1 z x)
    (hinj : InjOn (fun x => X x + z x • n x) k)
    (hreg : ∀ x ∈ k, Function.Injective (fderiv ℝ (fun y => X y + z y • n y) x))
    (hmem : ∀ x ∈ k, ∀ᶠ y in 𝓝 x, X y + z y • n y ∈ S)
    (hint : IntegrableOn d ((fun x => X x + z x • n x) '' k) (surfaceMeasure Space))
    (hd : ∀ y ∈ (fun x => X x + z x • n x) '' k,
      surface_density (fun x v => G (x, v)) S y (d y)) :
    IntegrableOn (fun x => gapFrameDensity G X n i A x
      (gapTestJet (fun y => gapRaise (e y).symm) z x)) k (gapParamArea X) ∧
    (∫ y in (fun x => X x + z x • n x) '' k, d y ∂surfaceMeasure Space) =
    ∫ x in k, gapFrameDensity G X n i A x
      (gapTestJet (fun y => gapRaise (e y).symm) z x) ∂gapParamArea X := by
  let f := fun y => X y + z y • n y
  have hf (x : Plane) (hx : x ∈ k) : ContDiffAt ℝ 1 f x :=
    (hX x hx).add ((hz x hx).smul (hn x hx))
  let L := fun x => gapFrameDensity G X n i A x
    (gapTestJet (fun y => gapRaise (e y).symm) z x)
  have heq : (fun x => gapJac f x * (d ∘ f) x) =ᵐ[(surfaceMeasure Plane).restrict k]
      (fun x => gapJac X x * L x) := by
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    obtain ⟨hjac, horth⟩ := gap_graph_jacobian (hunit x hx) (hi x hx) (hdX x hx) (hdn x hx)
      ((hz x hx).differentiableAt one_ne_zero)
    have he := gap_surface_density_mul (f := f) (x := x) hG (hd _ (mem_image_of_mem f hx))
      ((hf x hx).differentiableAt one_ne_zero) (hreg x hx) (hmem x hx) horth
    simp only [Function.comp_apply, gapJac]
    rw [hjac, mul_comm _ (fderiv ℝ X x).toLinearMap.normDet, mul_assoc, he]
    rfl
  constructor
  · have hc : ContinuousOn f k := fun x hx => (hf x hx).continuousAt.continuousWithinAt
    have hp : IntegrableOn (d ∘ f) k (gapParamArea f) := by
      unfold IntegrableOn at hint
      rw [← gap_map_paramArea hk hinj hf hreg] at hint
      exact hint.comp_aemeasurable (hc.aemeasurable hk.measurableSet)
    exact (integrableOn_gapParamArea_iff hk.measurableSet hX L).mpr
      (((integrableOn_gapParamArea_iff hk.measurableSet hf _).mp hp).congr_fun_ae heq)
  · rw [integral_gap_area_image hk hinj hf hreg hint.1, integral_gapParamArea hk.measurableSet hX]
    exact integral_congr_ae heq

end RemovableSingularityLean.LocalGeometry
