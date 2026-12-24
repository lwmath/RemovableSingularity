/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVShape
public import RemovableSingularityLean.LocalGeometry.LogGapGeometricField
public import RemovableSingularityLean.RemovalCriteria.LeafBarrier
import RemovableSingularityLean.OneSidedCurvature.TubeFluxEstimate
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.NormNum

/-!
# Independence of the angular energy from the local equation

§4. The local normals agree up to a constant sign near
the surface point. Relative differentials are compared only on tangent
directions. The projected coordinate gradients then change by the same
sign while the fibre Hessian is unchanged.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {S : Set E3} {x : E3} {g : E3 → ℝ}

/-- A defining equation supplies the local continuous normal on the surface. -/
theorem tube_energy_normal (hg : defines_surface_at 2 g S x) :
    ∀ᶠ y in 𝓝[S] x, ‖gapLocalNormal g y‖ = 1 ∧ ∃ f, defines_surface_at 1 f S y ∧
      ∀ v, fderiv ℝ f y v = 0 → ⟪gapLocalNormal g y,v⟫ = 0 := by
  filter_upwards [(gap_local_normal_eventually hg).filter_mono nhdsWithin_le_nhds] with y hy
  obtain ⟨_,hn,hf,ho⟩ := hy
  exact ⟨hn,g,⟨hf.1.of_le (by norm_num),hf.2⟩,fun v => (ho v).mp⟩

/-- The tangential derivative of a negative test has the opposite sign. -/
theorem tube_energy_neg (hx : x ∈ S) (hg : defines_surface_at 2 g S x)
    (f : E3 → ℝ) : gapBaseGradient S (-f) x = -gapBaseGradient S f x := by
  have H : ∃ k, defines_surface_at 2 k S x := ⟨g,hg⟩
  let n := gapLocalNormal H.choose x
  obtain ⟨_,hn,_,ho⟩ := (gap_local_normal_eventually H.choose_spec).self_of_nhds
  rw [gapBaseGradient,gapBaseGradient,gapBaseNormal,dite_eq_left H,
    NormedSpace.normalize_eq_self_of_norm_eq_one hn]
  apply ext_inner_right ℝ
  intro v
  have ht : v - ⟪n,v⟫ • n ∈ tangentConeAt ℝ S x := by
    rw [gap_tangentConeAt_eq hx H.choose_spec hn (fun z => (ho z).mp),SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,hn,one_pow,mul_one,sub_self]
  have hp (ζ : E3 → ℝ) :
      ⟪gapTangentialGradient S n ζ x,v⟫ = fderivWithin ℝ ζ S x (v - ⟪n,v⟫ • n) := by
    rw [gapTangentialGradient,inner_sub_left,real_inner_smul_left,mul_comm _ ⟪n,v⟫,
      ← real_inner_comm n (gradientWithin ζ S x),← real_inner_smul_right,← inner_sub_right,
      inner_gradientWithin_left]
  rw [hp,inner_neg_left,hp]
  by_cases hf : DifferentiableWithinAt ℝ f S x
  · exact hf.neg.hasFDerivWithinAt.unique_on hf.hasFDerivWithinAt.neg ht
  rw [fderivWithin_zero_of_not_differentiableWithinAt hf,
    fderivWithin_zero_of_not_differentiableWithinAt (mt differentiableWithinAt_neg_iff.mp hf)]
  simp

theorem tube_energy_sign {F : E3 → E3 → ℝ} {S : Set E3} {x : E3} {g k : E3 → ℝ}
    (hx : x ∈ S) (hg : defines_surface_at 2 g S x) (hk : defines_surface_at 2 k S x)
    (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z) (N : E3 → E3) (a : E3) :
    let E := fun g : E3 → ℝ =>
      let P := joP F (x,leafNormal g x)
      let v := fun y => svProj (N y) (leafNormal g y)
      let X := fun i => gapBaseGradient S (fun y => ⟪b₃ i,v y⟫) x
      (∑ i, P (X i) (X i)) - P a a
    E g = E k := by
  intro E
  have he : leafNormal g =ᶠ[𝓝[S] x] leafNormal k ∨ leafNormal g =ᶠ[𝓝[S] x] -leafNormal k :=
    gap_normal_eventuallyEq_or_neg hx
      (gap_local_normal_eventually hg).self_of_nhds.1.continuousAt.continuousWithinAt
      (gap_local_normal_eventually hk).self_of_nhds.1.continuousAt.continuousWithinAt
      (tube_energy_normal hg) (tube_energy_normal hk)
  have hP : joP F (x,leafNormal g x) = joP F (x,leafNormal k x) := by
    rcases he with h|h
    · rw [h.self_of_nhdsWithin hx]
    rw [h.self_of_nhdsWithin hx,Pi.neg_apply,tube_hessian_even hh]
  let q := fun (f : E3 → ℝ) (i : Fin 3) (y : E3) => ⟪b₃ i,svProj (N y) (leafNormal f y)⟫
  let X := fun f i => gapBaseGradient S (q f i) x
  let P := joP F (x,leafNormal k x)
  have hc {u v : E3 → ℝ} (h : u =ᶠ[𝓝[S] x] v) :
      gapBaseGradient S u x = gapBaseGradient S v x := by
    simp only [gapBaseGradient,gapTangentialGradient,gradientWithin,h.fderivWithin_eq_of_mem hx]
  dsimp only [E]
  rw [hP]
  refine congrArg (· - P a a) (Finset.sum_congr rfl ?_)
  intro i _
  change P (X g i) (X g i) = P (X k i) (X k i)
  rcases he with h|h
  · have hX : X g i = X k i := by
      apply hc
      filter_upwards [h] with y hy
      simp only [q,hy]
    rw [hX]
  have hX : X g i = -X k i := by
    refine (hc (v := -q k i) ?_).trans (tube_energy_neg hx hg _)
    filter_upwards [h] with y hy
    simp only [q,hy,Pi.neg_apply,map_neg,inner_neg_right]
  rw [hX,map_neg,map_neg,neg_apply,neg_neg]

end RemovableSingularityLean.OneSidedCurvature
