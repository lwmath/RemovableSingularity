/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.WeightTilt
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Curvature difference in a tube

§4. Use the same local defining function for
the normal and its shape. At a tie take the smaller difference. The
Hilbert–Schmidt difference stays bounded on compact parts of the
surface, even where this choice is discontinuous.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry RemovalCriteria MeasureTheory
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- Hilbert–Schmidt distance using a specified sign. -/
@[expose] noncomputable def tubeDistance (A A₀ : E3 →L[ℝ] E3) (σ : ℝ) : ℝ :=
  Real.sqrt (∑ j, ‖A (b₃ j) - σ • A₀ (b₃ j)‖ ^ 2)

/-- Both choices are allowed at a perpendicular tie. Taking the smaller
one makes the rule independent of the local defining equation. -/
@[expose] noncomputable def tubeChoice (t a b : ℝ) : ℝ :=
  if 0 < t then a else if t < 0 then b else min a b

theorem tube_choice_cases (t a b : ℝ) :
    (0 ≤ t ∧ tubeChoice t a b = a) ∨ (t ≤ 0 ∧ tubeChoice t a b = b) := by
  rcases lt_trichotomy 0 t with ht|ht|ht
  · exact Or.inl ⟨ht.le,by simp [tubeChoice,ht]⟩
  · subst t
    rcases le_total a b with h|h
    · exact Or.inl ⟨le_rfl,by simp [tubeChoice,min_eq_left h]⟩
    exact Or.inr ⟨le_rfl,by simp [tubeChoice,min_eq_right h]⟩
  exact Or.inr ⟨ht.le,by simp [tubeChoice,ht,ht.not_gt]⟩

theorem tube_choice_neg (t : ℝ) (A A₀ : E3 →L[ℝ] E3) :
    tubeChoice (-t) (tubeDistance (-A) A₀ 1) (tubeDistance (-A) A₀ (-1)) =
      tubeChoice t (tubeDistance A A₀ 1) (tubeDistance A A₀ (-1)) := by
  have he (σ : ℝ) : tubeDistance (-A) A₀ σ = tubeDistance A A₀ (-σ) := by
    unfold tubeDistance
    simp only [neg_apply,neg_smul,sub_neg_eq_add,neg_sub_left,norm_neg,add_comm]
  rw [he,he (-1),neg_neg]
  rcases lt_trichotomy 0 t with ht|ht|ht
  · simp [tubeChoice,ht,ht.not_gt]
  · simp [tubeChoice,← ht,min_comm]
  simp [tubeChoice,ht,ht.not_gt]

/-- The two shapes are extended by zero on their respective normals. -/
@[expose] noncomputable def tubeDefect (S : Set E3) (N : E3 → E3)
    (A₀ : E3 → E3 →L[ℝ] E3) (x : E3) : ℝ :=
  let n := gapBaseNormal S x
  let A := gapTangentialShape S n x
  tubeChoice ⟪n x,N x⟫ (tubeDistance A (A₀ x) 1) (tubeDistance A (A₀ x) (-1))

theorem weight_defect_compact {S U : Set E3} {A₀ : E3 → E3 →L[ℝ] E3} (N : E3 → E3)
    (hs : embedded_surface S) (hu : S ⊆ U) (ha : ContinuousOn A₀ U)
    (Z : Set E3) (hk : IsCompact Z) (hz : Z ⊆ S) :
    ∃ d : ℝ, ∀ x ∈ Z, |tubeDefect S N A₀ x| ≤ d := by
  obtain ⟨L,hL⟩ := hk.exists_bound_of_continuousOn (ha.mono (hz.trans hu))
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn ((continuousOn_gapBaseCurvature hs).mono hz)
  refine ⟨Real.sqrt (2 * M ^ 2 + 3 * (2 * L ^ 2)),?_⟩
  intro x hx
  let n := gapBaseNormal S x
  let A := gapTangentialShape S n x
  obtain ⟨σ,hσ,he⟩ : ∃ σ : ℝ, ‖σ‖ = 1 ∧ tubeDefect S N A₀ x = tubeDistance A (A₀ x) σ := by
    rcases tube_choice_cases ⟪n x,N x⟫ (tubeDistance A (A₀ x) 1)
      (tubeDistance A (A₀ x) (-1)) with h|h
    · exact ⟨1,by simp,h.2⟩
    exact ⟨-1,by simp,h.2⟩
  rw [he]
  have hs₀ : (∑ j, ‖A (b₃ j)‖ ^ 2) ≤ M ^ 2 := by
    have hg : gapBaseCurvature S x ≤ M :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hM x hx))
    have hg' := pow_le_pow_left₀ (gapBaseCurvature_nonneg S x) hg 2
    rw [gapBaseCurvature,gapTangentialCurvature,Real.sq_sqrt (by positivity)] at hg'
    exact hg'
  change |Real.sqrt (∑ j, ‖A (b₃ j) - σ • A₀ x (b₃ j)‖ ^ 2)| ≤ _
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ j, (2 * ‖A (b₃ j)‖ ^ 2 + 2 * L ^ 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hb : ‖σ • A₀ x (b₃ j)‖ ≤ L := by
        rw [norm_smul,hσ,one_mul]
        exact ((A₀ x).le_opNorm _).trans (by rw [(b₃).norm_eq_one,mul_one]; exact hL x hx)
      have hd := (norm_sub_le (A (b₃ j)) _).trans (add_le_add_right hb _)
      refine (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans ?_
      nlinarith only [sq_nonneg (‖A (b₃ j)‖ - L)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      simpa using add_le_add_left (mul_le_mul_of_nonneg_left hs₀ zero_le_two) (3 * (2 * L ^ 2))

end RemovableSingularityLean.OneSidedCurvature
