/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffMove
public import RemovableSingularityLean.OneSidedCurvature.TubeAffCancel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Corrected affine sums at aligned normals

§4. The same three ambient coefficients occur on both
charts. Combine their errors with the change in the lifted terms.
Only the scalar equation contains the curvature difference.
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

private theorem tube_aff_sum_le {E : Type*} [NormedAddCommGroup E]
    {f : Fin 3 → E} {C : ℝ} (h : ∀ j, ‖f j‖ ≤ C) : ‖∑ j, f j‖ ≤ 3 * C := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => h j)).trans_eq ?_)
  simp

theorem tube_aff_sums {M : ℝ} (hM : 0 ≤ M) {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
    (∀ x ∈ B, ∀ n, n ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,n)) →
    tubeChordBounds F J₀ → ∀ {c : Fin 3 → ℝ} {v : Fin 3 → E3} {A T : Shape}
      {x y n N e : E3} {lam : ℝ} {Z W : E3 →L[ℝ] ℝ} {g g₀ : ℝ},
      (∀ j, |c j| ≤ 1) → (∀ j, ‖v j‖ ≤ 2 * M) → ‖T‖ ≤ M →
      x ∈ K → y ∈ K → ‖n‖ = 1 → ‖N‖ = 1 → 0 ≤ ⟪n,N⟫ →
      (Z,g) = (∑ j, tubeAffModel F (b₃ j) (c j) (v j) A (x,n)) →
      (W,g₀) = (∑ j, tubeAffModel F (b₃ j) (c j) (v j) T (y,N)) →
      W N = 0 → ‖e‖ = 1 → lam * ⟪N,e⟫ = 1 → |lam| ≤ 2 →
      let Y := lam • svProj N ((toDual ℝ E3).symm W)
      ‖Z - toDual ℝ E3 (tubeLiftFlux n e Y)‖ ≤ C * (‖x-y‖ + ‖n-N‖) ∧
        |g - ⟪n,e⟫ * (lam * g₀)| ≤ C * (‖A-T‖ + (‖x-y‖ + ‖n-N‖)) := by
  obtain ⟨L,hL,hfamily⟩ := tube_aff_move hM hJ₀
  refine ⟨15 * L,by positivity,?_⟩
  intro F hf hjet
    c v A T x y n N e lam Z W g g₀ hc hv ht hx hy hn hN ha hp hq hw he hl hla Y
  let P := fun j => tubeAffModel F (b₃ j) (c j) (v j) A (x,n)
  let Q := fun j => tubeAffModel F (b₃ j) (c j) (v j) T (y,N)
  have h (j) := hfamily hf hjet (A := A) ((b₃).orthonormal.1 j) (hc j) (hv j) ht hx hy hn hN ha
  have hb : ‖(W,g₀)‖ ≤ 3 * L := hq ▸ tube_aff_sum_le (f := Q) fun j => (h j).1
  have hW : ‖W‖ ≤ 3 * L := (norm_fst_le (W,g₀)).trans hb
  have hg : |g₀| ≤ 3 * L := (Real.norm_eq_abs g₀).symm.trans_le ((norm_snd_le (W,g₀)).trans hb)
  have hdiff : (Z,g) - (W,g₀) = ∑ j, (P j - Q j) := by
    rw [hp,hq,Finset.sum_sub_distrib]
  have hZ : ‖Z-W‖ ≤ 3 * (L * (‖x-y‖ + ‖n-N‖)) := by
    have H := congrArg Prod.fst hdiff
    simp only [Prod.fst_sub,Prod.fst_sum] at H
    rw [H]
    exact tube_aff_sum_le fun j => (h j).2.1
  have hG : |g-g₀| ≤ 3 * (L * (‖A-T‖ + (‖x-y‖ + ‖n-N‖))) := by
    have H := congrArg Prod.snd hdiff
    simp only [Prod.snd_sub,Prod.snd_sum] at H
    rw [H,← Real.norm_eq_abs]
    exact tube_aff_sum_le fun j => (Real.norm_eq_abs _).trans_le (h j).2.2
  constructor
  · have hu : ‖W - toDual ℝ E3 (tubeLiftFlux n e Y)‖ ≤ 2 * ‖n-N‖ * 2 * (3 * L) :=
      (tube_aff_cancel hw he hl n).2.trans (by gcongr)
    refine (norm_sub_le_norm_sub_add_norm_sub Z W _).trans ((add_le_add hZ hu).trans ?_)
    linarith only [mul_nonneg hL.le (norm_nonneg (x-y))]
  have hu : |g₀ - ⟪n,e⟫ * (lam * g₀)| ≤ ‖n-N‖ * 2 * (3 * L) :=
    (tube_aff_cancel_source he hl n g₀).trans (by gcongr)
  refine (abs_sub_le g g₀ _).trans ((add_le_add hG hu).trans ?_)
  linarith only [mul_nonneg hL.le (norm_nonneg (x-y)),mul_nonneg hL.le (norm_nonneg (n-N)),
    mul_nonneg hL.le (norm_nonneg (A-T))]

end RemovableSingularityLean.OneSidedCurvature
