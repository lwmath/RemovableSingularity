/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPhase
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Variation of the angular coefficients

§5. The derivative of the rotated quadratic form
is the same rotation of the derivative matrix. The determinant
and square root formulas require only one derivative of the entries.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- First variation of the determinant in the given frame. -/
@[expose] noncomputable def fluxDetChange (P H : Mat) : ℝ :=
  H 0 0 * P 1 1 + P 0 0 * H 1 1 - (H 0 1 * P 1 0 + P 0 1 * H 1 0)

/-- First variation of the square root of the determinant. -/
@[expose] noncomputable def fluxRhoChange (P H : Mat) : ℝ :=
  fluxDetChange P H / (2 * Real.sqrt P.det)

/-- First variation of the radial coefficient at angle t. -/
@[expose] noncomputable def fluxAChange (P H : Mat) (t : ℝ) : ℝ :=
  (fluxDetChange P H * fluxRotD P t - P.det * fluxRotD H t) / fluxRotD P t ^ 2

theorem flux_coeff_change {P H : Mat} {Q : ℝ → Mat}
    (hd : 0 < P.det) (h0 : Q 0 = P)
    (h : ∀ i j, HasDerivAt (fun u => Q u i j) (H i j) 0)
    {t : ℝ} (ht : 0 < fluxRotD P t) :
    HasDerivAt (fun u => Real.sqrt (Q u).det) (fluxRhoChange P H) 0 ∧
    HasDerivAt (fun u => fluxRotD (Q u) t) (fluxRotD H t) 0 ∧
    HasDerivAt (fun u => (Q u).det / fluxRotD (Q u) t) (fluxAChange P H t) 0 ∧
    HasDerivAt (fun u => Real.sqrt (Q u).det / fluxRotD (Q u) t)
      ((fluxRhoChange P H * fluxRotD P t - Real.sqrt P.det * fluxRotD H t) /
        fluxRotD P t ^ 2) 0 := by
  have he : HasDerivAt (fun u => (Q u).det) (fluxDetChange P H) 0 := by
    simp only [Matrix.det_fin_two,fluxDetChange,← h0]
    exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  have hr : HasDerivAt (fun u => Real.sqrt (Q u).det) (fluxRhoChange P H) 0 := by
    simpa only [h0,fluxRhoChange] using he.sqrt (by rw [h0]; exact hd.ne')
  have hv : HasDerivAt (fun u => fluxRotD (Q u) t) (fluxRotD H t) 0 :=
    (((h 0 0).mul_const ((-Real.sin t) ^ 2)).add
      ((((h 0 1).add (h 1 0)).mul_const (-Real.sin t)).mul_const (Real.cos t))).add
      ((h 1 1).mul_const (Real.cos t ^ 2))
  have hn : fluxRotD (Q 0) t ≠ 0 := h0.symm ▸ ht.ne'
  refine ⟨hr,hv,?_,?_⟩
  · have hd' := he.div hv hn
    rw [h0] at hd'
    exact hd'
  · have hd' := hr.div hv hn
    rw [h0] at hd'
    exact hd'

end RemovableSingularityLean.IntrinsicFlux
