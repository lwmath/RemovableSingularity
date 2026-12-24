/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffAlign
public import RemovableSingularityLean.LocalGeometry.JOBase
import RemovableSingularityLean.LocalGeometry.JOPotential
public import RemovableSingularityLean.OneSidedCurvature.TubeChordBounds
import RemovableSingularityLean.OneSidedCurvature.TubeAffShape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Potential bound for the logarithmic test

The vertical Hessian gives a quadratic term in the two shape
columns and the horizontal forcing gives a linear term. Either
aligned sign bounds the column lengths by the sum of the defect
and the reference Hessian bound.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ

private theorem tube_log_columns {M d : ℝ} (hM : 0 ≤ M) (V : Fin 2 → E3)
    (hv : ∀ i, ‖V i‖ ≤ d + M) :
    ‖V 0‖ ^ 2 + ‖V 1‖ ^ 2 + (‖V 0‖ + ‖V 1‖ + 3) ≤
      (5 + 4 * M ^ 2 + 2 * M) * (1 + d ^ 2) := by
  have h (i) := pow_le_pow_left₀ (norm_nonneg _) (hv i) 2
  linarith only [h 0, h 1, hv 0, hv 1, sq_nonneg (d - M), sq_nonneg (d - 1),
    mul_nonneg hM (sq_nonneg d), mul_nonneg (sq_nonneg M) (sq_nonneg d)]

private theorem tube_log_potential_bound {F : E3 → E3 → ℝ} {M d L : ℝ} {x n : E3}
    {E V : Fin 2 → E3} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (h₂ : ‖D (D (Function.uncurry F)) (x,n)‖ ≤ L)
    (h₃ : ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ L)
    (hn : ‖n‖ = 1) (hE : Orthonormal ℝ E) (hv : ∀ i, ‖V i‖ ≤ d + M) :
    |joQ F (x,n) E V| ≤ L * (5 + 4 * M ^ 2 + 2 * M) * (1 + d ^ 2) := by
  have hP (i) : |joP F (x,n) (V i) (V i)| ≤ L * ‖V i‖ ^ 2 := by
    rw [sq, ← mul_assoc]
    exact joP_bound hg h₂ _ _
  have hR := joR_bound hg h₃ hE V n
  rw [hn, mul_one, Fin.sum_univ_two] at hR
  rw [joQ, Fin.sum_univ_two]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (hP 0) (hP 1))) hR).trans ?_)
  rw [← mul_add, ← mul_add, mul_assoc L (5 + 4 * M ^ 2 + 2 * M)]
  exact mul_le_mul_of_nonneg_left (tube_log_columns hM V hv) hL

/-- Uniform quadratic growth of the Jacobi potential in the curvature
defect, for an arbitrary local defining equation and orthonormal frame. -/
theorem tube_log_potential {M : ℝ} (hM : 0 ≤ M)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ ball (0 : E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      tubeChordBounds F J₀ →
    ∀ {S : Set E3} {x e : E3} {g w : E3 → ℝ} {E : Fin 2 → E3},
      embedded_surface S → x ∈ S → defines_surface_at 2 g S x → x ∈ closedBall 0 (1 / 2) →
      ‖e‖ = 1 → ContDiffAt ℝ 2 w (x - ⟪e,x⟫ • e) → ‖D w (x - ⟪e,x⟫ • e)‖ ≤ 1 →
      ‖D (D w) (x - ⟪e,x⟫ • e)‖ ≤ M → Orthonormal ℝ E →
      let n := leafNormal g x
      let A := (D (leafNormal g) x).comp (svProj n)
      let d := tubeDefect S (leafNormal (graphHeight e w)) (tubeReference e w) x
      |joQ F (x,n) E (fun i => A (E i))| ≤ C * (1 + d ^ 2) := by
  refine ⟨J₀ * (5 + 4 * M ^ 2 + 2 * M), by positivity, ?_⟩
  intro F hf hchord
    S x e g w E hs hx hg hx' he hw hl hm hE n A d
  have hn : ‖n‖ = 1 := (gap_local_normal_eventually hg).self_of_nhds.2.1
  have hc := hf x (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hx') n
    (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  obtain ⟨h₂,h₃⟩ := (hchord x hx' n (by rw [hn]; constructor <;> norm_num)).2
  let T := tubeReference e w x
  have hT : ‖T‖ ≤ M := tube_reference_norm (U := {x}) (w := w) he
    (by rintro _ rfl; exact hw) (by rintro _ rfl; exact hl) (by rintro _ rfl; exact hm)
    (mem_singleton x)
  have hA : ‖A‖ ≤ d + M := by
    have hd := (graphHeight_jet_bounds he hw hl hm).1.differentiableAt (by decide)
    rcases tube_aff_align hs hx hg he hd with h | h
    · exact (norm_le_norm_sub_add A T).trans (add_le_add h.2.2 hT)
    rw [← norm_neg A]
    exact (norm_le_norm_sub_add (-A) T).trans (add_le_add h.2.2 hT)
  refine tube_log_potential_bound hM hJ₀.le hc h₂ h₃ hn hE fun i => ?_
  exact (A.le_of_opNorm_le hA (E i)).trans_eq (by rw [hE.1, mul_one])

end RemovableSingularityLean.OneSidedCurvature
