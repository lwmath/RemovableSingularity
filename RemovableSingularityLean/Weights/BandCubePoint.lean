/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeRecurrence
public import RemovableSingularityLean.Weights.BandLineSquare
public import RemovableSingularityLean.Weights.BandEdgeDifference
import RemovableSingularityLean.OrderedLine.ApplyLine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Physical output on the faces and omitted centers

§6. This uses the normal list only. No vertical comparison
or distance from the faces is needed. The same bound handles both
choices of the mixed product.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real OrderedLine MeasureTheory LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace

theorem band_cube_point {F : E3 → E3 → ℝ} {x n : E3} {s : Finset ℝ} {m g : ℝ → ℝ}
    {L J θ T d A c K : ℝ} {Y Z : ℝ → E3} {Q : E3 →L[ℝ] E3}
    (hn : ‖n‖ = 1) (hm : ∀ i ∈ s, 0 < m i) (h0 : 0 ∈ s) (hθ : 0 < θ) (ht : 0 < T)
    (hg : Continuous g) (hs : Function.support g ⊆ Icc (L-J) (L+J))
    (hpos : ∀ t, 0 ≤ g t) (hone : ∫ t, g t = 1)
    (hd : 0 < d) (hA : 0 < A) (hc : c ∈ Icc (0:ℝ) 1) (hK : 0 < K)
    (hP : ∀ v, ⟪n,v⟫ = 0 → joP F (x,n) v v ∈ Icc 0 (K*‖v‖^2))
    (hQ : ‖Q‖ ≤ K) (hY : ∀ i ∈ s, i ≠ 0 → d*‖Y i‖ ≤ A)
    (hZ : ∀ i ∈ s, d*‖Z i‖ ≤ A) (hz : ⟪n,Z 0⟫ = 0) :
    let H := svProj n (interiorAverage s m g θ T Z 0)
    let V := Z 0 - c • H
    let P := joP F (x,n)
    let E := edgeAverage s m g θ T (fun _ _ i => Q (Y i)) Z 0
    0 ≤ P (Z 0) (Z 0) ∧ P V V ∈ Icc 0 ((4*K*A^2)*(1/d^2)) ∧
      |E| ∈ Icc 0 ((4*K*A^2)*(1/d^2)) := by
  intro H V P E
  have hB (i) (hi : i ∈ s) : ‖Z i‖ ≤ A/d := (le_div_iff₀' hd).mpr (hZ i hi)
  have hh : ‖H‖ ≤ A/d := by
    refine (tube_proj_le hn _).trans ?_
    rw [interiorAverage_matrix hm h0 hθ hg hs]
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_of_le_one_left (div_pos hA hd).le
      (sum_interiorMatrix_le_one hm h0 hθ (WithTop.coe_pos.mpr ht) hg hs hpos hone)))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have h := interiorMatrix_nonneg hm h0 hi hθ hpos (T : WithTop ℝ)
    rw [norm_smul,Real.norm_of_nonneg h]
    exact mul_le_mul_of_nonneg_left (hB i hi) h
  have hv : ‖V‖ ≤ 2*(A/d) := by
    have h : ‖c • H‖ ≤ A/d := by
      rw [norm_smul,Real.norm_of_nonneg hc.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc.2).trans hh
    exact (norm_sub_le _ _).trans (by linarith only [h,hB 0 h0])
  have ht' : ⟪n,V⟫ = 0 := by
    unfold V
    rw [inner_sub_right,hz,real_inner_smul_right,
      show ⟪n,H⟫ = 0 from tube_proj_tangent hn _,mul_zero,sub_zero]
  obtain ⟨hl,hu⟩ := hP V ht'
  refine ⟨(hP _ hz).1,⟨hl,hu.trans ?_⟩,abs_nonneg _,?_⟩
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) hK.le).trans_eq
      (by ring)
  have he := band_edge_difference (Y := fun i => Q (Y i)) (V := Z) (Z := fun _ => 0)
    hm h0 hθ ht hg hs hpos hone (mul_pos hK (div_pos hA hd)) (div_pos hA hd)
    (fun i hi hne => (Q.le_of_opNorm_le hQ _).trans (mul_le_mul_of_nonneg_left
      ((le_div_iff₀' hd).mpr (hY i hi hne)) hK.le)) (fun i hi => by simpa using hB i hi)
  have he' : edgeAverage s m g θ T (fun _ _ i => Q (Y i)) (fun _ => 0) 0 = 0 := by
    simpa using edgeAverage_smul (s := s) (m := m) (k := g) (θ := θ) (T := T)
      (fun _ _ i => Q (Y i)) Z 1 0 0
  rw [he',sub_zero] at he
  refine he.trans ?_
  have h : 0 ≤ K*A^2*(1/d^2) := by positivity
  linarith only [h,show 2*(K*(A/d))*(A/d) = 2*(K*A^2*(1/d^2)) by ring]

end RemovableSingularityLean.Weights
