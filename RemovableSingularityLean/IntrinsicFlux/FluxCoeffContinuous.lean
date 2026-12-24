/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAngularForms
import Mathlib.Analysis.Real.Sqrt

/-!
# Continuity of the radial and determinant variations

§5. Work at angle zero in the moving frame. The
denominators are the transverse coefficient and the positive square
root of the determinant.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

theorem flux_coeff_continuous {X : Type*} [TopologicalSpace X] {p : X}
    {P H : X → Mat}
    (hP : ∀ i j, ContinuousAt (fun q => P q i j) p)
    (hH : ∀ i j, ContinuousAt (fun q => H q i j) p)
    (hd : 0 < (P p).det) (he : 0 < P p 1 1) :
    ContinuousAt (fun q => Real.sqrt (P q).det) p ∧
    ContinuousAt (fun q => fluxDRho (P q) (H q)) p ∧
    ContinuousAt (fun q => fluxDA (P q) 0 (H q)) p := by
  have hc : ContinuousAt (fun q => (P q).det) p := by
    simp_rw [Matrix.det_fin_two]
    exact ((hP 0 0).mul (hP 1 1)).sub ((hP 0 1).mul (hP 1 0))
  have hδ : ContinuousAt (fun q => fluxDetChange (P q) (H q)) p :=
    (((hH 0 0).mul (hP 1 1)).add ((hP 0 0).mul (hH 1 1))).sub
      (((hH 0 1).mul (hP 1 0)).add ((hP 0 1).mul (hH 1 0)))
  refine ⟨hc.sqrt,hδ.div (continuousAt_const.mul hc.sqrt)
    (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hd).ne'),?_⟩
  have h0 (M : Mat) : fluxRotD M 0 = M 1 1 := by simp [fluxRotD,frameQuadratic]
  change ContinuousAt (fun q => fluxAChange (P q) (H q) 0) p
  simp only [fluxAChange,h0]
  exact ((hδ.mul (hP 1 1)).sub (hc.mul (hH 1 1))).div ((hP 1 1).pow 2)
    (pow_ne_zero _ he.ne')

end RemovableSingularityLean.IntrinsicFlux
