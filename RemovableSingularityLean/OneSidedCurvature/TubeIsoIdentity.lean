/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import RemovableSingularityLean.LocalGeometry.JOTangent
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The scalar part of the anisotropic tilt energy

§4. Apply the two-dimensional Cayley–Hamilton identity
to the product of the shape difference and the elliptic operator.
The first trace measures the error from the trace-free identity.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open InnerProductSpace LocalGeometry
open scoped RealInnerProductSpace

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {n : E3}

/-- Pair the characteristic equation with a tangent vector. Both
traces can be computed in the ambient basis since the normal is killed. -/
private theorem tube_iso_pair {A : E3 →L[ℝ] E3} (hn : ‖n‖ = 1) (ha : A n = 0)
    (v w : E3) (hw : ⟪n,w⟫ = 0) :
    let t := ∑ i, ⟪b₃ i,A (b₃ i)⟫
    let Z := ∑ i, ⟪b₃ i,A (A (b₃ i))⟫
    2 * ⟪w,A (A v)⟫ - Z * ⟪w,v⟫ = t * (2 * ⟪w,A v⟫ - t * ⟪w,v⟫) := by
  obtain ⟨e,he,ht⟩ := jo_patch_frame hn
  have hen (i) : ⟪e i,n⟫ = 0 := (real_inner_comm n _).trans (ht i)
  have ho : Orthonormal ℝ ![e 0,e 1,n] := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [orthonormal_iff_ite.mp he,ht,hen,hn,he.1]
  let b := OrthonormalBasis.mk ho
    (ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  have htr (L : E3 →L[ℝ] E3) (hL : L n = 0) :
      (∑ i, ⟪b₃ i,L (b₃ i)⟫) = ⟪e 0,L (e 0)⟫ + ⟪e 1,L (e 1)⟫ := by
    have h := (L.toLinearMap.trace_eq_sum_inner b₃).symm.trans
      (L.toLinearMap.trace_eq_sum_inner b)
    refine h.trans ?_
    simp only [Fin.sum_univ_three,b,OrthonormalBasis.coe_mk]
    change ⟪e 0,L (e 0)⟫ + ⟪e 1,L (e 1)⟫ + ⟪n,L n⟫ = _
    rw [hL,inner_zero_right,add_zero]
  have hex (y : E3) :
      ⟪e 0,y⟫ • e 0 + ⟪e 1,y⟫ • e 1 + ⟪n,y⟫ • n = y := by
    have h := b.sum_repr y
    simp only [OrthonormalBasis.repr_apply_apply,Fin.sum_univ_three,b,OrthonormalBasis.coe_mk] at h
    exact h
  have hA (x y : E3) : ⟪x,A y⟫ =
      ⟪e 0,y⟫ * ⟪x,A (e 0)⟫ + ⟪e 1,y⟫ * ⟪x,A (e 1)⟫ := by
    have h := congrArg A (hex y)
    rw [← h,map_add,map_add,map_smul,map_smul,map_smul,ha,smul_zero,add_zero,
      inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have hW (y : E3) : ⟪w,y⟫ =
      ⟪e 0,w⟫ * ⟪e 0,y⟫ + ⟪e 1,w⟫ * ⟪e 1,y⟫ := by
    have h := hex w
    rw [hw,zero_smul,add_zero] at h
    exact (congrArg (fun z => ⟪z,y⟫) h.symm).trans (by
      rw [inner_add_left,real_inner_smul_left,real_inner_smul_left])
  have h₂ := htr (A.comp A) (by rw [ContinuousLinearMap.comp_apply,ha,map_zero])
  simp only [ContinuousLinearMap.comp_apply] at h₂
  dsimp only
  rw [htr A ha,h₂,hW,hW v,hW (A v),hA (e 0) (A v),hA (e 1) (A v),
    hA (e 0) v,hA (e 1) v,hA (e 0) (A (e 0)),hA (e 1) (A (e 1))]
  ring

/-- Exact isotropy identity with the full first-trace correction.
The normal kernel condition on the second factor may be dropped. -/
theorem tube_iso_identity {R B : E3 →L[ℝ] E3} (hn : ‖n‖ = 1)
    (hR : R n = 0) (_hB : B n = 0)
    (hsR : ∀ v w, ⟪R v,w⟫ = ⟪v,R w⟫) (hsB : ∀ v w, ⟪B v,w⟫ = ⟪v,B w⟫) :
    let t := ∑ i, ⟪R (B (b₃ i)),b₃ i⟫
    let Z := ∑ i, ⟪R (B (R (b₃ i))),B (b₃ i)⟫
    ∀ v, 2 * ⟪R (B (R v)),B (R v)⟫ - Z * ⟪R v,v⟫ =
      t * (2 * ⟪R v,B (R v)⟫ - t * ⟪R v,v⟫) := by
  intro t Z v
  let A := B.comp R
  have ha : A n = 0 := by
    change B (R n) = 0
    rw [hR,map_zero]
  have hw : ⟪n,R v⟫ = 0 := by rw [← hsR,hR,inner_zero_left]
  have ht : t = ∑ i, ⟪b₃ i,A (b₃ i)⟫ := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hsR,hsB]
    rfl
  have hz : Z = ∑ i, ⟪b₃ i,A (A (b₃ i))⟫ := by
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm,hsB]
    rfl
  rw [ht,hz,real_inner_comm (B (R v)),hsB (R v)]
  exact tube_iso_pair hn ha v (R v) hw

end RemovableSingularityLean.OneSidedCurvature
