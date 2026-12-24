/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapChart
public import RemovableSingularityLean.LocalGeometry.LogGapEuler
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Continuity of the tangential test jet

§2 of `gaplemma`. Each component of the gradient is the
coordinate differential evaluated on the corresponding frame vector.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A C¹ test gives a continuous value and gradient in a moving orthonormal
frame when its vectors vary continuously in chart coordinates. -/
theorem continuousOn_gapTestJet {s : Set Plane} {e : Plane → Plane ≃L[ℝ] Plane}
    {ψ : Plane → ℝ} (hs : IsOpen s)
    (he : ∀ v, ContinuousOn (fun x => (e x).symm v) s) (hψ : ContDiffOn ℝ 1 ψ s) :
    ContinuousOn (gapTestJet (fun x => gapRaise (e x).symm) ψ) s := by
  let g (x : Plane) := gapRaise (e x).symm (fderiv ℝ ψ x)
  have hc : ContinuousOn (fun x j => g x j) s := by
    refine continuousOn_pi.mpr fun j => ?_
    have hd := hψ.continuousOn_fderiv_of_isOpen hs le_rfl
    refine (hd.clm_apply (he (EuclideanSpace.basisFun (Fin 2) ℝ j))).congr ?_
    intro x _
    exact (EuclideanSpace.inner_basisFun_real (Fin 2) (g x) j).symm.trans (inner_gapRaise _ _ _)
  exact hψ.continuousOn.prodMk ((PiLp.continuous_toLp 2 _).comp_continuousOn hc)

end RemovableSingularityLean.LocalGeometry
