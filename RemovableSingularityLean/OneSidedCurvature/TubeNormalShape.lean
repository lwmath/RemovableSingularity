/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeNormalHS
public import RemovableSingularityLean.OneSidedCurvature.TubeLocalShape
import Mathlib.Tactic.Positivity

/-!
# Sharp curvature comparison with the defining Hessian

§6. Both projections in the shape operator
contract the Hilbert–Schmidt norm. In the tangent frame the
defining gradient has norm one and both projections are redundant.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

theorem tube_normal_shape {T : Set E3} {p : E3} {h : E3 → ℝ}
    (hT : embedded_surface T) (hp : p ∈ T) (hc : ContDiffAt ℝ 2 h p)
    (hu : 1 ≤ ‖gradient h p‖) (hz : ∀ᶠ z in 𝓝 p, z ∈ T ↔ h z = 0) :
    let A := D (gradient h) p
    let n := leafNormal h p
    let K := Real.sqrt (∑ j : Fin 3, ‖A (b₃ j)‖ ^ 2)
    gapBaseCurvature T p ≤ K ∧
      (‖gradient h p‖ = 1 → (∀ w, svProj n (A (svProj n w)) = A w) →
        gapBaseCurvature T p = K) := by
  intro A n K
  have hh : defines_surface_at 2 h T p := by
    refine ⟨hc.contMDiffAt,?_,hz⟩
    rw [mfderiv_eq_fderiv]
    intro he
    change D h p = 0 at he
    exact (norm_pos_iff.mp (zero_lt_one.trans_le hu)) (by rw [gradient,he,map_zero])
  have hg := norm_pos_iff.mp (zero_lt_one.trans_le hu)
  have hn : ‖n‖ = 1 := NormedSpace.norm_normalize hg
  have hshape := (tube_shape_formula hc hg).2.2
  let B := gapTangentialShape T (gapBaseNormal T p) p
  have hnorm (w) : ‖gradient h p‖ * ‖B w‖ = ‖svProj n (A (svProj n w))‖ := by
    have H := congrArg norm (hshape (svProj n w))
    rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _)] at H
    unfold B
    rcases tube_local_shape hT hp hh with ⟨_,he⟩|⟨_,he⟩
    · rw [he]; exact H
    rw [he,neg_apply,norm_neg]
    exact H
  change Real.sqrt (∑ j : Fin 3, ‖B (b₃ j)‖ ^ 2) ≤ K ∧ _
  constructor
  · apply Real.sqrt_le_sqrt
    refine le_trans (b := ∑ j : Fin 3, ‖A (svProj n (b₃ j))‖ ^ 2) ?_ (tube_normal_hs A hn)
    refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    exact (le_mul_of_one_le_left (norm_nonneg _) hu).trans
      ((hnorm _).le.trans (tube_proj_le hn _))
  intro hunit hproj
  change Real.sqrt (∑ j : Fin 3, ‖B (b₃ j)‖ ^ 2) = Real.sqrt (∑ j : Fin 3, ‖A (b₃ j)‖ ^ 2)
  have h (w) : ‖B w‖ = ‖A w‖ := by
    simpa only [hunit,one_mul,hproj] using hnorm w
  simp only [h]

end RemovableSingularityLean.OneSidedCurvature
