/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffPolynomial
public import RemovableSingularityLean.OneSidedCurvature.TubeChordJet
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Uniform estimates for the affine coefficients

§4. Bound the reference coefficients and their variation
along the chord of aligned normals with the shape held fixed.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Shape" => E3 →L[ℝ] E3
local notation "Args" => (E3 × ℝ) × (E3 × Shape)
local notation "W" => E3 × E3
local notation "Jet" => E3 × (W →L[ℝ] ℝ) × (W →L[ℝ] W →L[ℝ] ℝ)
local notation "Data" => Args × Jet
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "B" => ball (0 : E3) 1

theorem tube_aff_model_bound {M L : ℝ} (hM : 0 ≤ M) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
    (∀ x ∈ B, ∀ n, n ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,n)) →
    tubeChordBounds F L → ∀ {a : E3} {c : ℝ} {v : E3} {A : Shape},
      ‖a‖ = 1 → |c| ≤ 1 → ‖v‖ ≤ 2 * M → ‖A‖ ≤ M + 1 →
      ∀ {x n : E3}, x ∈ K → ‖n‖ = 1 →
      ‖tubeAffModel F a c v A (x,n)‖ ≤ C ∧
      ∀ {y N : E3}, y ∈ K → ‖N‖ = 1 → 0 ≤ ⟪n,N⟫ →
        ‖tubeAffModel F a c v A (x,n) - tubeAffModel F a c v A (y,N)‖ ≤
          C * (‖x-y‖ + ‖n-N‖) := by
  let R := 2*M + L + 1
  obtain ⟨C,hC,hb⟩ := tube_aff_polynomial_bound R
  have h₁ : 1 ≤ max 1 L := le_max_left _ _
  refine ⟨C * max 1 L,by positivity,?_⟩
  intro F hf hjet a c v A ha hco hv hA x n hx hn
  let G := Function.uncurry F
  let p : Args := ((a,c),v,A)
  let J := fun (y N : E3) => (N,D G (y,N),D (D G) (y,N))
  have hvp : ‖p‖ ≤ R := by
    simp only [p,Prod.norm_def,max_le_iff,Real.norm_eq_abs]
    unfold R
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  have ht (y N : E3) (hy : y ∈ K) (hN : ‖N‖ = 1) :
      (p,J y N) ∈ closedBall (0 : Data) R ∧
        tubeAffModel F a c v A (y,N) = tubeAffPolynomial (p,J y N) := by
    have hg := hf _ (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hy) _
      (norm_ne_zero_iff.mp (hN.trans_ne one_ne_zero))
    obtain ⟨h₁',h₂',_⟩ := hjet _ hy N (by rw [hN]; constructor <;> norm_num)
    refine ⟨?_,tube_aff_polynomial_eq hg a c v A⟩
    rw [mem_closedBall]
    change max (dist p 0) (dist (J y N) 0) ≤ R
    refine max_le (by rw [dist_zero_right]; exact hvp) ?_
    have hl : L ≤ R := by unfold R; linarith only [hM]
    change max (dist N 0) (max (dist (D G (y,N)) 0) (dist (D (D G) (y,N)) 0)) ≤ R
    simp only [G,dist_zero_right,max_le_iff]
    exact ⟨by unfold R; linarith only [hM,hL,hN],h₁'.trans hl,(dist_zero_right (D (D G) (y,N))).trans_le (h₂'.trans hl)⟩
  obtain ⟨hx',heq⟩ := ht x n hx hn
  rw [heq]
  refine ⟨(hb _ hx').1.trans (le_mul_of_one_le_right hC.le h₁),?_⟩
  intro y N hy hN hann
  obtain ⟨hy',heq'⟩ := ht y N hy hN
  rw [heq',mul_assoc]
  refine ((hb _ hx').2 _ hy').trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero]
  apply max_le (by positivity)
  exact tube_chord_jet hL hf hjet hx hy hn hN hann

end RemovableSingularityLean.OneSidedCurvature
