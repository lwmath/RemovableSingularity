/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassPolar
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Continuity of the gradient norm in the weighted cell integral

§4. A relative C¹ test admits continuous representatives
of its differential locally. They agree on the tangent plane, which
suffices after orthogonal projection. The normal need only be local.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology LocalGeometry InnerProductSpace
open scoped RealInnerProductSpace ContDiff

variable {S M : Set E3} {w : E3 → ℝ} {x : E3}

private theorem mass_gradient_repr {f : E3 → ℝ} (hs : embedded_surface S)
    (hx : x ∈ S) (hf : defines_surface_at 2 f S x)
    {A : E3 →L[ℝ] ℝ} (ha : HasFDerivWithinAt w A S x) :
    let n := gapLocalNormal f x
    let a := (toDual ℝ E3).symm A
    ‖gapBaseGradient S w x‖ = ‖a - ⟪n,a⟫ • n‖ := by
  intro n a
  obtain ⟨_,hn,_,ho⟩ := (gap_local_normal_eventually hf).self_of_nhds
  rw [(gap_base_norms hs hx (gapGeometricEnergy_eq_localNormal hx hf)).2 w,
    NormedSpace.normalize_eq_self_of_norm_eq_one hn]
  congr 1
  apply ext_inner_right ℝ
  intro v
  have ht : v - ⟪n,v⟫ • n ∈ tangentConeAt ℝ S x := by
    rw [gap_tangentConeAt_eq hx hf hn (fun z => (ho z).mp), SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, sub_self]
  have he := ha.differentiableWithinAt.hasFDerivWithinAt.unique_on ha ht
  change ⟪gradientWithin w S x - ⟪n,gradientWithin w S x⟫ • n,v⟫ = _
  rw [← inner_gradientWithin_left, ← toDual_symm_apply] at he
  rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    mul_comm _ ⟪n,v⟫, mul_comm _ ⟪n,v⟫, ← real_inner_comm n (gradientWithin w S x),
    ← real_inner_comm n a, ← real_inner_smul_right, ← real_inner_smul_right,
    ← inner_sub_right, ← inner_sub_right]
  exact he

theorem mass_gradient_continuous (hs : embedded_surface S) (hm : M ⊆ S)
    (hw : ∀ y ∈ M, ContDiffWithinAt ℝ 1 w S y) :
    ContinuousOn (fun y => ‖gapBaseGradient S w y‖) M := by
  intro x hx
  obtain ⟨f,hf⟩ := hs x (hm hx)
  obtain ⟨V,hV,_,_,A,hA,hc⟩ :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt' (n := 0) (by simp)).mp
      (by simpa using hw x hx : ContDiffWithinAt ℝ (0 + 1) w S x)
  rw [insert_eq_of_mem (hm hx)] at hV
  let a := fun y => (toDual ℝ E3).symm (A y)
  let n := gapLocalNormal f
  have ha : ContinuousWithinAt a S x :=
    (toDual ℝ E3).symm.continuous.continuousAt.comp_continuousWithinAt hc.continuousWithinAt
  have hn : ContinuousWithinAt n S x :=
    (gap_local_normal_eventually hf).self_of_nhds.1.continuousAt.continuousWithinAt
  apply ContinuousWithinAt.mono _ hm
  refine (ha.sub ((hn.inner (𝕜 := ℝ) ha).smul hn)).norm.congr_of_eventuallyEq_of_mem ?_ (hm hx)
  filter_upwards [hV, self_mem_nhdsWithin,
    (gap_local_normal_eventually hf).filter_mono nhdsWithin_le_nhds] with y hy hyS hyf
  exact mass_gradient_repr hs hyS hyf.2.2.1 (hA y hy)

end RemovableSingularityLean.OneSidedCurvature
