/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Radial and angular identities in the oriented frame

§5. The positive quarter turn sends the first
frame vector to the second. Keeping the trace term explicit fixes its
sign before using the stationarity equation.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- Left multiplication by the positive quarter turn. -/
@[expose] noncomputable def fluxJP (P : Mat) : Mat :=
  !![-P 1 0, -P 1 1; P 0 0, P 0 1]

/-- The matrix acting on the radial normal derivative. -/
@[expose] noncomputable def fluxMZero (P : Mat) : Mat :=
  let ρ := Real.sqrt P.det
  (P 1 1)⁻¹ • (ρ • (1 : Mat) - (P 0 1 / ρ) • fluxJP P)

theorem flux_frame_radial {P : Mat} (hp : P.IsSymm) (hv : 0 < P 1 1) :
    ∀ i, P i 0 - (P 0 1 / P 1 1) * P i 1 = if i = 0 then P.det / P 1 1 else 0 := by
  intro i
  fin_cases i <;> simp [Matrix.det_fin_two, hp.apply 0 1] <;> field_simp
  ring

theorem flux_frame_identity {P A : Mat} (hp : P.IsSymm) (ha : A.IsSymm)
    (hd : 0 < P.det) (hv : 0 < P 1 1) :
    let ρ := Real.sqrt P.det
    ∀ i, (fluxMZero P * A) i 0 = (fluxJP P * A) i 1 / ρ -
      (P * A).trace * fluxJP P i 1 / (ρ * P 1 1) := by
  intro ρ i
  have hr : 0 < ρ := Real.sqrt_pos.mpr hd
  have hpoly : P.det * A i 0 - P 0 1 * (fluxJP P * A) i 0 =
      P 1 1 * (fluxJP P * A) i 1 - (P * A).trace * fluxJP P i 1 := by
    fin_cases i <;>
      simp [fluxJP, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
        Matrix.det_fin_two, hp.apply 0 1, ha.apply 0 1] <;> ring
  rw [fluxMZero, smul_mul_assoc, sub_mul, smul_mul_assoc, one_mul, smul_mul_assoc,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply]
  calc
    _ = (P.det * A i 0 - P 0 1 * (fluxJP P * A) i 0) / (ρ * P 1 1) := by
      change (P 1 1)⁻¹ * (ρ * A i 0 - P 0 1 / ρ * (fluxJP P * A) i 0) = _
      rw [← show ρ ^ 2 = P.det from Real.sq_sqrt hd.le]
      field_simp
    _ = _ := by
      rw [hpoly]
      field_simp

end RemovableSingularityLean.IntrinsicFlux
