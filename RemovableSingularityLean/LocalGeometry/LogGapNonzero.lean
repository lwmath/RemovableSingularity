/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapChart
public import RemovableSingularityLean.LocalGeometry.LogGapEuler
public import RemovableSingularityLean.LocalGeometry.LogGapFrame
import RemovableSingularityLean.LocalGeometry.LogGapAreaCompare
import RemovableSingularityLean.LocalGeometry.LogGapJacobian
import RemovableSingularityLean.LocalGeometry.LogGapTubeDomain

/-!
# Nonvanishing of the graph area vector

§2 of `gaplemma`. The bound on height times curvature keeps
the graph regular. Its positive Jacobian ensures that the area vector
used to evaluate the integrand is nonzero.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

/-- At the given height and slope, the graph differential is injective
and the second argument of the ambient integrand is nonzero. -/
theorem gap_jet_nonzero {X n : Plane → Space} {z : Plane → ℝ} {x : Plane}
    {i : Plane → Plane →ₗᵢ[ℝ] Space} {e : Plane → Plane ≃L[ℝ] Plane} {A : Plane → Shape}
    (hX : ContDiffAt ℝ 1 X x) (hn : ContDiffAt ℝ 1 n x) (hz : ContDiffAt ℝ 1 z x)
    (hunit : ‖n x‖ = 1) (hi : ∀ v, ⟪n x, i x v⟫ = 0)
    (hdX : HasFDerivAt X ((i x).toContinuousLinearMap.comp (e x).toContinuousLinearMap) x)
    (hdn : HasFDerivAt n ((i x).toContinuousLinearMap.comp
      ((Matrix.toEuclideanLin (A x)).toContinuousLinearMap.comp (e x).toContinuousLinearMap)) x)
    (hpos : 0 ≤ z x) (hsmall : z x * ‖(Matrix.toEuclideanLin (A x)).toContinuousLinearMap‖ ≤ 1 / 2) :
    Function.Injective (fderiv ℝ (fun y => X y + z y • n y) x) ∧
      (gapJet (X x) (n x) (i x) (gapFrameCofactor (A x)) (A x).trace (A x).det
        (gapTestJet (fun y => gapRaise (e y).symm) z x)).2 ≠ 0 := by
  obtain ⟨_, _, hx, _, hreg⟩ := exists_gap_tube_domain hX hn hunit hi hdX hdn hpos hsmall
  have hinj := gap_graph_regular hX hn hz (hreg _ hx)
  refine ⟨hinj, ?_⟩
  have hjac := (gap_graph_jacobian hunit hi hdX hdn (hz.differentiableAt one_ne_zero)).1
  have hp := gapJac_pos hinj
  rw [gapJac, hjac] at hp
  rw [gapJet_eq_of_frame]
  exact norm_ne_zero_iff.mp (left_ne_zero_of_mul hp.ne')

end RemovableSingularityLean.LocalGeometry
