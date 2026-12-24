/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.WeightDefect
public import RemovableSingularityLean.LocalGeometry.SVShape
import RemovableSingularityLean.OneSidedCurvature.TubeMeasurable
import RemovableSingularityLean.OneSidedCurvature.TubeAligned
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith

/-!
# Choosing a defining equation for the trace comparison

§4. Choose the sign of a local equation at
the evaluation point. At a perpendicular tie the sign realizes the
smaller shape difference. Either sign then gives the same distance
between the unit normals.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff Manifold

local notation "D" => fderiv ℝ

variable {S : Set E3} {x e : E3} {w : E3 → ℝ}

private theorem tube_trace_neg {g : E3 → ℝ} (hg : defines_surface_at 2 g S x) :
    defines_surface_at 2 (-g) S x ∧ leafNormal (-g) = -leafNormal g := by
  have hc : ContDiffAt ℝ 2 g x := hg.1.contDiffAt
  refine ⟨⟨hc.neg.contMDiffAt,?_,?_⟩,?_⟩
  · have hn := hg.2.1
    rw [mfderiv_eq_fderiv] at hn ⊢
    rw [fderiv_neg]
    exact neg_ne_zero.mpr hn
  · filter_upwards [hg.2.2] with y hy
    rwa [Pi.neg_apply, neg_eq_zero]
  · funext y
    rw [Pi.neg_apply, leafNormal, leafNormal, gradient, gradient, fderiv_neg, map_neg,
      norm_neg, smul_neg]

private theorem tube_trace_choose (hs : embedded_surface S) (hx : x ∈ S)
    (N : E3 → E3) (A₀ : E3 → E3 →L[ℝ] E3) :
    ∃ g : E3 → ℝ,
      let n := leafNormal g x
      let A := (D (leafNormal g) x).comp (svProj n)
      defines_surface_at 2 g S x ∧ 0 ≤ ⟪n,N x⟫ ∧
        tubeDefect S N A₀ x = tubeDistance A (A₀ x) 1 := by
  obtain ⟨g,hg⟩ := hs x hx
  let n := leafNormal g x
  let A := (D (leafNormal g) x).comp (svProj n)
  have he : tubeDefect S N A₀ x =
      tubeChoice ⟪n,N x⟫ (tubeDistance A (A₀ x) 1) (tubeDistance A (A₀ x) (-1)) :=
    tube_defect_local hs hx hg
  rcases tube_choice_cases ⟪n,N x⟫ (tubeDistance A (A₀ x) 1) (tubeDistance A (A₀ x) (-1))
    with h|h
  · exact ⟨g,hg,h.1,he.trans h.2⟩
  obtain ⟨hg',hn⟩ := tube_trace_neg hg
  have hproj : svProj (-n) = svProj n := by
    apply ContinuousLinearMap.ext
    intro z
    change z - ⟪-n,z⟫ • (-n) = z - ⟪n,z⟫ • n
    rw [inner_neg_left, neg_smul, smul_neg, neg_neg]
  have hshape : (D (leafNormal (-g)) x).comp (svProj (leafNormal (-g) x)) = -A := by
    rw [hn, fderiv_neg, Pi.neg_apply, hproj]
    rfl
  have hdist : tubeDistance (-A) (A₀ x) 1 = tubeDistance A (A₀ x) (-1) := by
    unfold tubeDistance
    simp only [neg_apply, neg_smul, sub_neg_eq_add, neg_sub_left, norm_neg, add_comm]
  refine ⟨-g,hg',?_,?_⟩
  · rw [hn, Pi.neg_apply, inner_neg_left, neg_nonneg]
    exact h.1
  · rw [hshape,hdist]
    exact he.trans h.2

/-- The selected normal is close to the upward normal and the corresponding
shape realizes the defect, also when the two normals are perpendicular. -/
theorem tube_trace_align (hs : embedded_surface S) (hx : x ∈ S) (he : ‖e‖ = 1)
    (hd : DifferentiableAt ℝ (graphHeight e w) x) (A₀ : E3 → E3 →L[ℝ] E3) :
    let N := leafNormal (graphHeight e w)
    ∃ g : E3 → ℝ,
      let n := leafNormal g x
      let A := (D (leafNormal g) x).comp (svProj n)
      defines_surface_at 2 g S x ∧ ‖n‖ = 1 ∧ 0 ≤ ⟪n,N x⟫ ∧
        ‖n - N x‖ ≤ 2 * tubeTilt S e w x ∧ tubeDefect S N A₀ x = tubeDistance A (A₀ x) 1 := by
  intro N
  obtain ⟨g,hg,ha,hA⟩ := tube_trace_choose hs hx N A₀
  let n := leafNormal g x
  obtain ⟨_,hn,_,ho⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have hu : euclideanUnitNormal S x n :=
    ⟨hn,g,⟨hg.1.of_le (by decide),hg.2⟩,fun v => (ho v).mp⟩
  obtain ⟨m,hm,_,_,hclose⟩ := tube_aligned_normal hs hx hu he hd
  refine ⟨g,hg,hn,ha,?_,hA⟩
  rcases hm with rfl|rfl
  · exact hclose
  refine le_trans ?_ hclose
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_neg, inner_neg_left]
  change 0 ≤ ⟪n,N x⟫ at ha
  change ‖n‖ ^ 2 - 2 * ⟪n,N x⟫ + ‖N x‖ ^ 2 ≤ ‖n‖ ^ 2 - 2 * -⟪n,N x⟫ + ‖N x‖ ^ 2
  linarith only [ha]

end RemovableSingularityLean.OneSidedCurvature
