/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Pointwise flux and exterior derivative of the angular form

§4. The exterior derivative calculation starts with the
expansion by the product rule. Neither estimate uses an inverse power
of the length of the unregularized trace-free part.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open RemovalCriteria Matrix

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Vec" => Fin 2 → ℝ
local notation "J" => (!![0, -1; 1, 0] : Mat)

@[expose] noncomputable def higherWedge (X Y : Vec) : ℝ :=
  X 0 * Y 1 - X 1 * Y 0

@[expose] noncomputable def higherAngular (a b V : ℝ) (X Y : Vec) : Vec :=
  (V ^ 2)⁻¹ • (a • Y - b • X)

@[expose] noncomputable def higherLog (a b V : ℝ) (X Y : Vec) : Vec :=
  (V ^ 2)⁻¹ • (a • X + b • Y)

variable {a b V C D l L : ℝ} {P : Mat}

theorem higher_log_covariant (a b V : ℝ) (da db ω : Vec) :
    higherLog a b V (da - (2*b) • ω) (db + (2*a) • ω) = higherLog a b V da db ∧
    higherAngular a b V (da - (2*b) • ω) (db + (2*a) • ω) =
      (V ^ 2)⁻¹ • (a • db - b • da + (2*(a^2 + b^2)) • ω) := by
  constructor <;> ext i <;>
    simp only [higherLog, higherAngular, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] <;>
    ring

/-- Expansion of dθ after applying the exterior product rule. -/
theorem higher_angular_deriv (hv : V ^ 2 = 1 + a ^ 2 + b ^ 2) (da db ω : Vec) (K : ℝ) :
    let N := a • db - b • da + (2*(a^2 + b^2)) • ω
    let Z := a • da + b • db
    let X := da - (2*b) • ω
    let Y := db + (2*a) • ω
    (-2) * higherWedge Z N / V^4 +
      (2 * higherWedge da db + 4 * higherWedge Z ω + 2 * (a^2+b^2) * K) / V^2 =
      2 * higherWedge X Y / V^4 + 2 * (a^2+b^2) * K / V^2 := by
  intro N Z X Y
  have hp : V ≠ 0 := by
    intro he
    rw [he] at hv
    nlinarith only [hv, sq_nonneg a, sq_nonneg b]
  field_simp
  simp only [hv, higherWedge, N, Z, X, Y, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem higher_flux_error (hl : 0 < l) (hL : 0 ≤ L) (hs : P.IsSymm)
    (he : frameElliptic l L P) (X Y : Vec) (hC : 0 ≤ C)
    (hv : V ^ 2 = 1 + a ^ 2 + b ^ 2)
    (hr : higherSq (higherDefect P X Y) ≤ C * V ^ 4) :
    higherSq ((Real.sqrt P.det)⁻¹ • (P *ᵥ higherLog a b V X Y) -
      J *ᵥ higherAngular a b V X Y) ≤ L * C / l ^ 2 * V ^ 2 := by
  let d := Real.sqrt P.det
  have hd : l ≤ d := (higher_root_det hl hs he).2
  have hd' := hl.trans_le hd
  have hv' : 0 < V ^ 2 := by rw [hv]; positivity
  have hp : V ≠ 0 := by
    intro he
    simp [he] at hv'
  let W := P *ᵥ (a • X + b • Y) - d • (J *ᵥ (a • Y - b • X))
  have hW : higherSq W ≤ L * C * V ^ 6 :=
    higher_log_error hl hL hs he X Y (by linarith only [hv]) hr
  have hq : d⁻¹ • (P *ᵥ higherLog a b V X Y) - J *ᵥ higherAngular a b V X Y =
      (d * V ^ 2)⁻¹ • W := by
    rw [higherLog, higherAngular, mulVec_smul, mulVec_smul]
    ext i
    simp only [W, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
  rw [hq]
  have hsq (r : ℝ) : higherSq (r • W) = r^2 * higherSq W := by
    simp only [higherSq, Pi.smul_apply, smul_eq_mul, mul_pow, mul_add]
  rw [hsq, inv_pow, inv_mul_le_iff₀ (by positivity)]
  refine hW.trans ?_
  calc
    _ = (l * V ^ 2) ^ 2 * (L * C / l ^ 2 * V ^ 2) := by field_simp
    _ ≤ _ := by gcongr

theorem higher_div_lower (hl : 0 < l) (hs : P.IsSymm) (he : frameElliptic l L P)
    (X Y : Vec) {K : ℝ} (hC : 0 ≤ C) (hv : V ^ 2 = 1 + a ^ 2 + b ^ 2)
    (hr : higherSq (higherDefect P X Y) ≤ C * V ^ 4) (hk : |K| ≤ D * V ^ 2) :
    -(2 * higherWedge X Y / V^4 + 2 * (a^2+b^2) * K / V^2) ≥
      -(C / (2*l) + 2*D) * V^2 := by
  have hv' : 1 ≤ V ^ 2 := by linarith only [hv, sq_nonneg a, sq_nonneg b]
  have hp : 0 < V ^ 2 := zero_lt_one.trans_le hv'
  have hu : 0 < V ^ 4 := by rw [show V^4 = (V^2)^2 by ring]; positivity
  have h₁ : 2 * higherWedge X Y / V^4 ≤ C / (2*l) := by
    rw [div_le_iff₀ hu]
    refine (mul_le_mul_of_nonneg_left (higher_det_error hl hs he X Y hC hr)
      zero_le_two).trans_eq ?_
    ring
  have h₂ : 2 * (a^2+b^2) * K / V^2 ≤ 2 * D * V ^ 2 := by
    rw [div_le_iff₀ hp]
    refine (mul_le_mul_of_nonneg_left (le_abs_self K) (by positivity : 0 ≤ 2 * (a^2+b^2))).trans ?_
    refine (mul_le_mul (show 2 * (a^2+b^2) ≤ 2 * V^2 by linarith only [hv])
      hk (abs_nonneg _) (by positivity)).trans_eq (by ring)
  linarith only [h₁, h₂, le_mul_of_one_le_right (show 0 ≤ C / (2*l) by positivity) hv']

end RemovableSingularityLean.OneSidedCurvature
