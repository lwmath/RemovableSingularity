/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxApproximation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# Infinitesimal rotation of a frame

The angular derivative of a smooth covector field is its ambient
derivative applied to the velocity of the rotating frame.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open scoped ContDiff

local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ

/-- Infinitesimal rotation with fixed base point and normal. -/
@[expose] noncomputable def fluxSpin (p : Data) : Data := ((0,0), ![p.2 1,-p.2 0])

theorem flux_spin (p : Data) : HasDerivAt (fluxOrbit p) (fluxSpin p) 0 := by
  have hc : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
  have hs : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have h : HasDerivAt (fluxRotate p.2) ![p.2 1,-p.2 0] 0 := by
    refine hasDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · simpa only [zero_smul,one_smul,zero_add] using!
        (hc.smul_const (p.2 0)).add (hs.smul_const (p.2 1))
    · simpa only [neg_smul,one_smul,zero_smul,add_zero] using!
        (hs.neg.smul_const (p.2 0)).add (hc.smul_const (p.2 1))
  exact (hasDerivAt_const _ p.1).prodMk h

theorem flux_angular_D_spin {B : Data → Cov} (hb : ContDiff ℝ ∞ B) (p : Data) :
    fluxAngularD B p = fderiv ℝ B p (fluxSpin p) := by
  have he : fluxOrbit p 0 = p := Prod.ext rfl (flux_rotate_zero p.2)
  exact ((hb.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (flux_spin p) he.symm).deriv

end RemovableSingularityLean.IntrinsicFlux
