/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTRadial
import RemovableSingularityLean.LocalGeometry.DTContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict comparison at a positive contact

§2. A single exponent works at every radius at most one. The
absolute value estimate for the contracted Hessian suffices, without
choosing the signs of the first and zeroth order coefficients.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff


local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {K ν m c b : ℝ} {p y : E} {A : Mat} {v : E → ℝ}

private theorem dt_radial_trace (hc : 0 < c) (hm : 1 ≤ m) (hy : y ≠ p)
    (ha : ∀ i j, A i j = A j i ∧ |A i j| ≤ K)
    (he : ∀ z : E, ν * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, A i j * z i * z j) :
    let T := c * (‖y-p‖ ^ 2) ^ (-m-1)
    4*m*(m+1)*T*ν - 2*m*T*(2*K) ≤
      ∑ i, ∑ j, A i j * D (D (dtProfile p m c b)) y (e i) (e j) := by
  intro T
  have hs : 0 < ‖y-p‖ ^ 2 := pow_pos (norm_sub_pos_iff.mpr hy) _
  have ht : 0 < T := mul_pos hc (Real.rpow_pos_of_pos hs _)
  have hm' : 0 < m := zero_lt_one.trans_le hm
  let L := 4*m*(m+1)*T / ‖y-p‖ ^ 2
  have ha' : A 0 0 + A 1 1 ≤ 2*K := by
    linarith only [(abs_le.mp (ha 0 0).2).2, (abs_le.mp (ha 1 1).2).2]
  have hid : 4*m*(m+1)*T*ν = L * (ν * ‖y-p‖ ^ 2) := by
    rw [mul_comm ν, ← mul_assoc L, show L * ‖y-p‖ ^ 2 = _ from div_mul_cancel₀ _ hs.ne']
  rw [hid]
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_left (he (y-p))
    (show 0 ≤ L by unfold L; positivity)) (mul_le_mul_of_nonneg_left ha' (by positivity))) ?_
  have hform (i j) : D (D (dtProfile p m c b)) y (e i) (e j) =
      L * (y-p) i * (y-p) j - 2*m*T * (if i = j then 1 else 0) := by
    rw [dt_profile_second m c b hy, EuclideanSpace.inner_basisFun_real,
      EuclideanSpace.inner_basisFun_real, orthonormal_iff_ite.mp (e).orthonormal]
  simp only [hform, Fin.sum_univ_two, ↓reduceIte, zero_ne_one, one_ne_zero]
  exact le_of_eq (by ring)

theorem dt_no_contact (hν : 0 < ν) (hK : 0 < K) (hm : 1 ≤ m) (hex : 2*K < (m+1)*ν)
    (hc : 0 < c) (hb : 0 ≤ b) (hy : y ≠ p) (hr : ‖y-p‖ ≤ 1)
    (hv : ContDiffAt ℝ 2 v y) (hp : 0 < v y)
    (ha : ∀ i j, A i j = A j i ∧ |A i j| ≤ K)
    (he : ∀ z : E, ν * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, A i j * z i * z j)
    (ht : |∑ i, ∑ j, A i j * D (D v) y (e i) (e j)| ≤ K * (|v y| + ‖D v y‖))
    (hval : v y ≤ dtProfile p m c b y)
    (hmax : IsLocalMax (fun z => dtProfile p m c b z - v z) y) : False := by
  obtain ⟨hg, htr⟩ := dt_contact hν (ha 1 0).1 he (dt_profile_smooth _ _ _ hy) hv hmax
  let T := c * (‖y-p‖ ^ 2) ^ (-m-1)
  have hs : 0 < ‖y-p‖ ^ 2 := pow_pos (norm_sub_pos_iff.mpr hy) _
  have hT : 0 < T := mul_pos hc (Real.rpow_pos_of_pos hs _)
  have hm' : 0 < m := zero_lt_one.trans_le hm
  have h₀ : |v y| ≤ m*T := by
    rw [abs_of_pos hp]
    refine hval.trans ((sub_le_self _ hb).trans ?_)
    rw [show c * (‖y-p‖ ^ 2) ^ (-m) = T * ‖y-p‖ ^ 2 by
      unfold T; rw [Real.rpow_sub_one hs.ne', mul_assoc, div_mul_cancel₀ _ hs.ne'], mul_comm T]
    exact mul_le_mul_of_nonneg_right ((pow_le_one₀ (norm_nonneg _) hr).trans hm) hT.le
  have h₁ : ‖D v y‖ ≤ 2*m*T := by
    rw [hg]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    rw [Real.norm_eq_abs, dt_profile_first _ _ _ hy, abs_mul,
      show -2*m*c * (‖y-p‖ ^ 2) ^ (-m-1) = -(2*m*T) by unfold T; ring, abs_neg,
      abs_of_pos (by positivity : 0 < 2*m*T)]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hr)) (by positivity)
  have hu := (dt_radial_trace hc hm hy ha he).trans (htr.trans ((le_abs_self _).trans
    (ht.trans (mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) hK.le))))
  linarith only [hu, mul_lt_mul_of_pos_left hex (show 0 < 4*m*T by positivity),
    show 0 < m*T*K by positivity]

end RemovableSingularityLean.LocalGeometry
