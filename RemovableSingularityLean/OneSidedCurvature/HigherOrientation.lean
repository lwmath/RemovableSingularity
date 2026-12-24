/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Frame changes for the angular flux

§4. For a fixed tangent vector the numerator of θ is a
commutator entry of the tensor and its covariant derivative. A simultaneous
change of normal sign has no effect. A reflection changes the sign, which
is canceled by rotation of the dual vector.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Matrix

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Vec" => Fin 2 → ℝ
local notation "J" => (!![0, -1; 1, 0] : Mat)

private theorem higher_conjugate_rotation (Q : Mat) :
    Q * J * Q.transpose = Q.det • J := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem higher_commutator (a b X Y : ℝ) :
    let T := (!![a,b;b,-a] : Mat)
    let W := (!![X,Y;Y,-X] : Mat)
    W * T - T * W = (2 * (a * Y - b * X)) • J := by
  intro T W
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [T, W] <;> ring

/-- Apply the tensor and derivative change of frame formulas to the
same tangent vector. The common sign ε allows reversal of the normal. -/
theorem higher_angular_change {Q : Mat} (hq : Q.transpose * Q = 1)
    {ε : ℝ} (hε : ε * ε = 1) {a b X Y a' b' X' Y' : ℝ}
    (ht : (!![a',b';b',-a'] : Mat) = ε • (Q * !![a,b;b,-a] * Q.transpose))
    (hw : (!![X',Y';Y',-X'] : Mat) = ε • (Q * !![X,Y;Y,-X] * Q.transpose)) :
    a' * Y' - b' * X' = Q.det * (a * Y - b * X) := by
  have hm (M N : Mat) :
      (ε • (Q * M * Q.transpose)) * (ε • (Q * N * Q.transpose)) =
        Q * (M * N) * Q.transpose := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hε, one_smul,
      ← mul_assoc, ← mul_assoc, mul_assoc (Q * M), hq, mul_one, mul_assoc Q M N]
  have h := higher_commutator a' b' X' Y'
  dsimp only at h
  rw [ht, hw, hm, hm, ← sub_mul, ← mul_sub, higher_commutator, mul_smul_comm,
    smul_mul_assoc, higher_conjugate_rotation] at h
  have he := congrArg (fun M : Mat => M 1 0) h
  simp at he
  linarith only [he]

/-- The rotated angular vector obeys the ordinary vector transformation
law for both components of the orthogonal group. -/
theorem higher_rotated_change {Q : Mat} (hq : Q.transpose * Q = 1) (θ : Vec) :
    J *ᵥ (Q.det • (Q *ᵥ θ)) = Q *ᵥ (J *ᵥ θ) := by
  rw [mulVec_smul, ← smul_mulVec, ← higher_conjugate_rotation, mulVec_mulVec,
    mul_assoc, hq, mul_one, mulVec_mulVec]

end RemovableSingularityLean.OneSidedCurvature
