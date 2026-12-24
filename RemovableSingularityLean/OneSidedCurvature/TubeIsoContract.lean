/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeIsoCost
import RemovableSingularityLean.OneSidedCurvature.TubeIsoCoercive
import RemovableSingularityLean.OneSidedCurvature.TubeIsoIdentity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contracted isotropy with the stationary trace error

§4. Use the reference elliptic form for the squared
tilt. In dimension two the inverse cofactor is the same form divided
by its determinant. The two contractions suffice for the logarithmic
test. No derivatives of a matrix square root are required.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set
open InnerProductSpace
open scoped RealInnerProductSpace

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Op" => E3 →L[ℝ] E3

variable {R A L T : Op} {K d a b : ℝ}

theorem tube_iso_contract {l : ℝ} (hl : 0 < l) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R A L T : Op} {n v : E3} {d u : ℝ},
      ‖R‖ ≤ K → ‖A‖ ≤ K → ‖T‖ ≤ d → ‖L‖ ≤ d → 0 ≤ u →
      ‖A - R‖ ≤ K * u → ‖L - T‖ ≤ K * u * (1 + d) →
      ‖n‖ = 1 → R n = 0 → T n = 0 →
      (∀ w z, ⟪R w,z⟫ = ⟪w,R z⟫) → (∀ w z, ⟪T w,z⟫ = ⟪w,T z⟫) →
      (∀ w, ⟪n,w⟫ = 0 → l * ‖w‖ ^ 2 ≤ ⟪R w,w⟫) →
      |∑ i, ⟪R (T (b₃ i)),b₃ i⟫| ≤ K * u →
      let Z := ∑ i, ⟪R (L (A (b₃ i))),L (b₃ i)⟫
      let X := ⟪R (L (A v)),L (A v)⟫
      let δ := C * u * (1 + d) * d
      l ^ 2 * ‖T‖ ^ 2 - δ ≤ Z ∧ 2 * X ≤ Z * ⟪A v,v⟫ + δ * ‖v‖ ^ 2 := by
  obtain ⟨J,hJ,hcost⟩ := tube_iso_cost hK
  refine ⟨3 * K ^ 3 + J * (2 + K),by positivity,?_⟩
  intro R A L T n v d u hR hA hT hL hu ha hb hn hr ht hsr hst hell htr Z X δ
  have hd := (norm_nonneg _).trans hT
  let Z₀ := ∑ i, ⟪R (T (R (b₃ i))),T (b₃ i)⟫
  obtain ⟨hz,hx⟩ := hcost hR hA hT hL hu ha hb v
  have hpos : 0 ≤ ⟪R v,v⟫ := by
    have hh := hell (v - ⟪n,v⟫ • n) (by
      rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
        hn,one_pow,mul_one,sub_self])
    rw [map_sub,map_smul,hr,smul_zero,sub_zero,inner_sub_right,real_inner_smul_right,
      hsr v n,hr,inner_zero_right,mul_zero,sub_zero] at hh
    exact (by positivity : 0 ≤ l * ‖v - ⟪n,v⟫ • n‖ ^ 2).trans hh
  constructor
  · have h₀ : l ^ 2 * ‖T‖ ^ 2 ≤ Z₀ :=
      tube_iso_coercive_tangent hl hn hsr hr hell ht
        (fun w => by rw [← hst,ht,inner_zero_left])
    have hj : J * u * (1 + d) * d ≤ δ := by
      unfold δ
      have hh : J ≤ 3 * K ^ 3 + J * (2 + K) := by
        linarith only [hJ,mul_pos hJ hK,pow_pos hK 3]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh hu) (by positivity)) hd
    exact sub_le_iff_le_add.mpr (h₀.trans (by linarith only [(abs_le.mp hz).1,hj]))
  have h₀ := tube_iso_trace_error hR hT ha hu htr (show Z₀ = _ from rfl)
    (tube_iso_identity hn hr ht hsr hst v) hpos
  have hv : |⟪A v,v⟫| ≤ K * ‖v‖ ^ 2 := (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (A.le_of_opNorm_le hA v) (norm_nonneg _)).trans_eq (by ring))
  have he := (le_abs_self ((Z₀ - Z) * ⟪A v,v⟫)).trans
    ((abs_mul _ _).trans_le (mul_le_mul ((abs_sub_comm _ _).trans_le hz) hv
      (abs_nonneg _) (by positivity)))
  unfold δ
  linarith only [h₀,he,(abs_le.mp hx).2]

end RemovableSingularityLean.OneSidedCurvature
