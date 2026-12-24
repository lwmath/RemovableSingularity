/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import RemovableSingularityLean.LocalGeometry.JODriftTrace
import Mathlib.Tactic.FinCases

/-!
# Angular energy in fixed ambient coordinates

§4. Resolve the three-coordinate energy in the frame
of the angular, normal and radial directions. After subtracting the
radial term, the nonnegative normal term can be discarded.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open ContinuousLinearMap LocalGeometry
open scoped RealInnerProductSpace

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

theorem tube_energy_rows {P : E3 →L[ℝ] E3 →L[ℝ] ℝ} (L : E3 →L[ℝ] E3) {u T N : E3}
    (hu : ‖u‖ = 1) (ht : ‖T‖ = 1) (hn : ‖N‖ = 1) (hut : ⟪u,T⟫ = 0)
    (hun : ⟪u,N⟫ = 0) (htn : ⟪T,N⟫ = 0) (hp : 0 ≤ P (L N) (L N)) :
    P (L T) (L T) ≤ (∑ i, P (L (b₃ i)) (L (b₃ i))) - P (L u) (L u) := by
  have he : Orthonormal ℝ ![T,N] := by
    have hnt : ⟪N,T⟫ = 0 := (real_inner_comm _ _).trans htn
    refine orthonormal_iff_ite.mpr fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [ht,hn,htn,hnt]
  have ho : ∀ i, ⟪u,![T,N] i⟫ = 0 := by
    intro i
    fin_cases i <;> simp [hut,hun]
  let X := L.comp (fst ℝ E3 E3)
  let Y := L.comp (snd ℝ E3 E3)
  let H := ((compL ℝ (E3 × E3) E3 ℝ).flip Y).comp (P.comp X)
  have h := jo_frame_trace hu he ho H
  rw [Fin.sum_univ_two] at h
  change (∑ i, P (L (b₃ i)) (L (b₃ i))) =
    P (L T) (L T) + P (L N) (L N) + P (L u) (L u) at h
  rw [h,add_sub_cancel_right]
  exact le_add_of_nonneg_right hp

end RemovableSingularityLean.OneSidedCurvature
