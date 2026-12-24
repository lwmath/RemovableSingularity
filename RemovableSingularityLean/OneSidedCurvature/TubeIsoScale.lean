/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeIsoContract
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scaling the isotropy error by the actual shape defect

§4. The height term in u can be enlarged to include
the shift. The estimate never divides by the tilt or the defect.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set
open InnerProductSpace
open scoped RealInnerProductSpace

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Op" => E3 →L[ℝ] E3

variable {R A L T : Op} {K d a b : ℝ}

theorem tube_iso_scale {l : ℝ} (hl : 0 < l) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R A L T : Op} {n v : E3} {D f u : ℝ},
      ‖R‖ ≤ K → ‖A‖ ≤ K → 0 ≤ D → f ∈ Icc (0 : ℝ) 1 → f ≤ u →
      ‖T‖ ≤ D + K * f → D ≤ 2 * (K * f + ‖T‖) →
      ‖A - R‖ ≤ K * u → ‖L - T‖ ≤ K * f * (1 + D) →
      ‖n‖ = 1 → R n = 0 → T n = 0 →
      (∀ w z, ⟪R w,z⟫ = ⟪w,R z⟫) → (∀ w z, ⟪T w,z⟫ = ⟪w,T z⟫) →
      (∀ w, ⟪n,w⟫ = 0 → l * ‖w‖ ^ 2 ≤ ⟪R w,w⟫) →
      |∑ i, ⟪R (T (b₃ i)),b₃ i⟫| ≤ K * u →
      let Z := ∑ i, ⟪R (L (A (b₃ i))),L (b₃ i)⟫
      let X := ⟪R (L (A v)),L (A v)⟫
      let δ := C * u * (1 + (D + u)) * (D + u)
      l ^ 2 / 8 * D ^ 2 - δ ≤ Z ∧ 2 * X ≤ Z * ⟪A v,v⟫ + δ * ‖v‖ ^ 2 := by
  obtain ⟨J,hJ,hcontract⟩ := tube_iso_contract hl hK
  let B := 1 + 2 * K
  have hB : 0 < B := by unfold B; positivity
  refine ⟨J * B ^ 2 + l ^ 2 * K ^ 2,by positivity,?_⟩
  intro R A L T n v D f u hR hA hD hf hfu hT hDT ha hb hn hr ht hsr hst hell htr Z X δ
  have hfp := hf.1
  have hu := hfp.trans hfu
  let d := B * (D + u)
  have he : D ≤ d := by
    unfold d B
    linarith only [hu,mul_nonneg hK.le (add_nonneg hD hu)]
  have he' : K * f * (1 + D) + (D + K * f) ≤ d := by
    unfold d B
    linarith only [hu,mul_le_mul_of_nonneg_left hfu hK.le,
      mul_le_of_le_one_left (mul_nonneg hK.le hD) hf.2,mul_nonneg hK.le hD]
  have hT' := hT.trans ((le_add_of_nonneg_left (by positivity : 0 ≤ K * f * (1 + D))).trans he')
  have hL : ‖L‖ ≤ d := (norm_le_norm_sub_add L T).trans ((add_le_add hb hT).trans he')
  have hb' : ‖L - T‖ ≤ K * u * (1 + d) := by
    refine hb.trans ?_
    gcongr
  obtain ⟨h₁,h₂⟩ := hcontract (v := v) hR hA hT' hL hu ha hb' hn hr ht hsr hst hell htr
  let E := u * (1 + (D + u)) * (D + u)
  have hE : f ^ 2 ≤ E := by
    have hh : f ≤ D + u := hfu.trans (le_add_of_nonneg_left hD)
    unfold E
    rw [sq]
    exact mul_le_mul (hfu.trans (le_mul_of_one_le_right hu (by linarith))) hh hfp (by positivity)
  have hj : J * u * (1 + d) * d ≤ J * B ^ 2 * E := by
    have hh : 1 + d ≤ B * (1 + (D + u)) := by unfold d B; linarith
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ J * u)) (hD.trans he)).trans_eq ?_
    unfold d E
    ring
  have hd : J * u * (1 + d) * d + l ^ 2 * K ^ 2 * f ^ 2 ≤ δ := by
    refine (add_le_add hj (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ l ^ 2 * K ^ 2))).trans_eq ?_
    unfold E δ
    ring
  refine ⟨?_,h₂.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right (by positivity : 0 ≤ l ^ 2 * K ^ 2 * f ^ 2)).trans hd) (sq_nonneg _)))⟩
  have h₃ : D ^ 2 ≤ 8 * (K ^ 2 * f ^ 2 + ‖T‖ ^ 2) := by
    linarith only [pow_le_pow_left₀ hD hDT 2,sq_nonneg (K * f - ‖T‖)]
  linarith only [h₁,hd,mul_le_mul_of_nonneg_left h₃ (sq_nonneg l)]

end RemovableSingularityLean.OneSidedCurvature
