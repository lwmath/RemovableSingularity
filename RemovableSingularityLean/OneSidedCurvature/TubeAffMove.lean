/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Changing the shape in the affine source

§4. The flux does not depend on the shape. The source
is affine in it. Apply the compact bound only to the reference
shape and the normalized difference, allowing arbitrary curvature
on the target.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Shape" => E3 →L[ℝ] E3
local notation "Args" => (E3 × ℝ) × (E3 × Shape)
local notation "Data" => Args × (E3 × E3)
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "B" => ball (0 : E3) 1
variable {F : E3 → E3 → ℝ}

private theorem tube_aff_linear (F : E3 → E3 → ℝ) (a : E3) (c : ℝ)
    (v : E3) (z : E3 × E3) (A T : Shape) (s : ℝ) :
    let G := fun U => (tubeAffModel F a c v U z).2
    G (T + s • A) - G T = s * (G A - G 0) := by
  intro G
  simp only [G,tubeAffModel,add_apply,smul_apply,zero_apply,inner_add_right,
    inner_zero_right,real_inner_smul_right,map_add,map_smul,map_zero,smul_eq_mul,
    Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const_zero]
  ring

theorem tube_aff_move {M : ℝ} (hM : 0 ≤ M) {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
    (∀ x ∈ B, ∀ n, n ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,n)) →
    tubeChordBounds F J₀ → ∀ {a : E3} {c : ℝ} {v : E3} {A T : Shape},
      ‖a‖ = 1 → |c| ≤ 1 → ‖v‖ ≤ 2 * M → ‖T‖ ≤ M →
      ∀ {x y n N : E3}, x ∈ K → y ∈ K → ‖n‖ = 1 → ‖N‖ = 1 → 0 ≤ ⟪n,N⟫ →
      let P := tubeAffModel F a c v A (x,n)
      let Q := tubeAffModel F a c v T (y,N)
      ‖Q‖ ≤ C ∧ ‖P.1 - Q.1‖ ≤ C * (‖x-y‖ + ‖n-N‖) ∧
        |P.2 - Q.2| ≤ C * (‖A-T‖ + (‖x-y‖ + ‖n-N‖)) := by
  obtain ⟨L,hL,hfamily⟩ := tube_aff_model_bound hM hJ₀
  refine ⟨2 * L,by positivity,?_⟩
  intro F hf hjet
    a c v A T ha hc hv hT x y n N hx hy hn hN hal P Q
  have ht : ‖T‖ ≤ M + 1 := by linarith
  have hb (U : Shape) (hu : ‖U‖ ≤ M + 1) :
      ‖(tubeAffModel F a c v U (x,n)).2‖ ≤ L :=
    (norm_snd_le _).trans (hfamily hf hjet ha hc hv hu hx hn).1
  let V := NormedSpace.normalize (A - T)
  have hV : ‖V‖ ≤ M + 1 := by
    unfold V
    by_cases h : A-T = 0
    · simp only [h, NormedSpace.normalize, smul_zero, norm_zero]
      positivity
    rw [NormedSpace.norm_normalize h]
    linarith
  have hq : ‖Q‖ ≤ L := (hfamily hf hjet ha hc hv ht hy hN).1
  have hmove := (hfamily hf hjet ha hc hv ht hx hn).2 hy hN hal
  let R := tubeAffModel F a c v T (x,n)
  have hlin := tube_aff_linear F a c v (x,n) V T ‖A-T‖
  dsimp only at hlin
  rw [show ‖A-T‖ • V = A-T from NormedSpace.norm_smul_normalize _,add_sub_cancel] at hlin
  have hchange : ‖P.2 - R.2‖ ≤ ‖A-T‖ * (L+L) := by
    unfold P R
    rw [hlin,norm_mul,Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hb V hV) (hb 0 (by rw [norm_zero]; positivity)))) (norm_nonneg _)
  have hle : L * (‖x-y‖ + ‖n-N‖) ≤ 2 * L * (‖x-y‖ + ‖n-N‖) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ⟨hq.trans (by linarith), (norm_fst_le (R-Q)).trans (hmove.trans hle),?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_sub_le_norm_sub_add_norm_sub P.2 R.2 Q.2).trans
    ((add_le_add hchange ((norm_snd_le (R-Q)).trans (hmove.trans hle))).trans_eq (by ring))

end RemovableSingularityLean.OneSidedCurvature
