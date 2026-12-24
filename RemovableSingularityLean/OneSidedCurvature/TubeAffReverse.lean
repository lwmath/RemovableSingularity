/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffEquation
import RemovableSingularityLean.OneSidedCurvature.TubeAffParity

/-!
# Reversal of the corrected affine coefficients

§4. Hold the reference normal field fixed when reversing
the normal on the comparison surface. The chart gradients then stay
unchanged. Both the flux and the source, including their lifted
corrections, acquire a minus sign.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Filter Topology LocalGeometry InnerProductSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {F : E3 → E3 → ℝ} {X N N' : Plane → E3} {x : Plane}
  {A A' : Plane → E3 →L[ℝ] E3}

/-- Reversal at one point suffices because the differentiated
coefficients involve the fixed reference field only. -/
theorem tube_aff_reverse_at (he : ∀ᶠ y in 𝓝 (X x), ∀ z : E3, F y (-z) = F y z)
    (hN : N' x = -N x) (hA : A' x = -A x)
    (m : Plane → E3) (f : Plane → Fin 2 → E3) (t e Y : E3) (d : ℝ) :
    tubeChartZ F X N' m t x - toDual ℝ E3 (tubeLiftFlux (N' x) e Y) =
      -(tubeChartZ F X N m t x - toDual ℝ E3 (tubeLiftFlux (N x) e Y)) ∧
    tubeChartG F X N' m A' f t x - ⟪N' x,e⟫ * d =
      -(tubeChartG F X N m A f t x - ⟪N x,e⟫ * d) := by
  let c := fun j y => ⟪b₃ j,svProj (m y) t⟫
  have h (j) := tube_aff_parity he (N x) (A x) (f x) (b₃ j) (c j x) (svGrad X (c j) x)
  have hz : tubeChartZ F X N' m t x = -tubeChartZ F X N m t x := by
    simp only [tubeChartZ, hN, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => (h j).1
  have hg : tubeChartG F X N' m A' f t x = -tubeChartG F X N m A f t x := by
    simp only [tubeChartG, hN, hA, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => (h j).2
  have hu : tubeLiftFlux (N' x) e Y = -tubeLiftFlux (N x) e Y := by
    simp only [tubeLiftFlux, hN, inner_neg_left, neg_smul, neg_sub_neg, neg_sub]
  rw [hz, hg, hu, map_neg, hN, inner_neg_left, neg_mul, neg_sub_neg, neg_sub_neg,
    neg_sub, neg_sub]
  exact ⟨rfl,rfl⟩

/-- Reversing the entire comparison chart leaves the reference data fixed. -/
theorem tube_aff_reverse (he : ∀ᶠ y in 𝓝 (X x), ∀ z : E3, F y (-z) = F y z)
    (N : Plane → E3) (A : Plane → E3 →L[ℝ] E3)
    (m : Plane → E3) (f : Plane → Fin 2 → E3) (t e Y : E3) (d : ℝ) :
    tubeChartZ F X (-N) m t x - toDual ℝ E3 (tubeLiftFlux (-N x) e Y) =
      -(tubeChartZ F X N m t x - toDual ℝ E3 (tubeLiftFlux (N x) e Y)) ∧
    tubeChartG F X (-N) m (-A) f t x - ⟪-N x,e⟫ * d =
      -(tubeChartG F X N m A f t x - ⟪N x,e⟫ * d) :=
  tube_aff_reverse_at (N' := -N) (A' := -A) he rfl rfl m f t e Y d

/-- The magnitudes agree for either pointwise choice of orientation.
No continuity of the sign choice is required. -/
theorem tube_aff_reverse_norm (he : ∀ᶠ y in 𝓝 (X x), ∀ z : E3, F y (-z) = F y z)
    (h : (N' x = N x ∧ A' x = A x) ∨ (N' x = -N x ∧ A' x = -A x))
    (m : Plane → E3) (f : Plane → Fin 2 → E3) (t e Y : E3) (d : ℝ) :
    ‖tubeChartZ F X N' m t x - toDual ℝ E3 (tubeLiftFlux (N' x) e Y)‖ =
      ‖tubeChartZ F X N m t x - toDual ℝ E3 (tubeLiftFlux (N x) e Y)‖ ∧
    |tubeChartG F X N' m A' f t x - ⟪N' x,e⟫ * d| =
      |tubeChartG F X N m A f t x - ⟪N x,e⟫ * d| := by
  rcases h with ⟨hN,hA⟩ | ⟨hN,hA⟩
  · simp only [tubeChartZ, tubeChartG, hN, hA, and_self]
  obtain ⟨hz,hg⟩ := tube_aff_reverse_at he hN hA m f t e Y d
  rw [hz, hg, norm_neg, abs_neg]
  exact ⟨rfl,rfl⟩

end RemovableSingularityLean.OneSidedCurvature
