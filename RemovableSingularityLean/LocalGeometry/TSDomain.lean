/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.NormNum

/-!
# A cover of the punctured ball by two slit balls

§2. Remove one of two opposite closed rays in each chart.
The overlap is the ball minus the axis. Radial compression identifies
this overlap with the complement of a subspace of codimension two.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric
open scoped RealInnerProductSpace

private theorem ts_axis {e : E3} (he : e ≠ 0) :
    IsConnected (ball (0 : E3) 1 ∩ ((ℝ ∙ e : Submodule ℝ E3) : Set E3)ᶜ) := by
  let P := ℝ ∙ e
  have hc : IsConnected (P : Set E3)ᶜ := by
    apply isConnected_compl_of_one_lt_codim
    apply Module.one_lt_rank_of_one_lt_finrank
    have h := P.finrank_quotient_add_finrank
    rw [show Module.finrank ℝ P = 1 from finrank_span_singleton he,
      finrank_euclideanSpace_fin] at h
    omega
  let h : OpenPartialHomeomorph E3 E3 := OpenPartialHomeomorph.univUnitBall
  have hs : h.source = univ := rfl
  have heq : h '' (P : Set E3)ᶜ = ball (0 : E3) 1 ∩ (P : Set E3)ᶜ := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      have hy' : y ∈ h.source := hs.symm ▸ mem_univ _
      refine ⟨h.map_source hy', fun hmem => hy ?_⟩
      rw [← h.left_inv hy']
      change OpenPartialHomeomorph.univUnitBall.symm (h y) ∈ P
      rw [OpenPartialHomeomorph.univUnitBall_symm_apply]
      exact P.smul_mem _ hmem
    · rintro ⟨hx,hp⟩
      refine ⟨h.symm x, fun hmem => hp ?_, h.right_inv hx⟩
      rw [← h.right_inv (show x ∈ h.target from hx)]
      change OpenPartialHomeomorph.univUnitBall (h.symm x) ∈ P
      rw [OpenPartialHomeomorph.univUnitBall_apply]
      exact P.smul_mem _ hmem
  rw [← heq]
  exact hc.image h (h.continuousOn.mono (by rw [hs]; exact subset_univ _))

private theorem ts_slit (P : Submodule ℝ E3) (L : E3 →L[ℝ] ℝ)
    {z : E3} (hz : z ∈ ball (0 : E3) 1) (hp : z ∈ P) (hl : 0 < L z) :
    let V := ball (0 : E3) 1 ∩ ((P : Set E3)ᶜ ∪ {x | 0 < L x})
    IsOpen V ∧ z ∈ V ∧ StarConvex ℝ z V := by
  refine ⟨isOpen_ball.inter (P.isClosed_of_finiteDimensional.isOpen_compl.union
    (isOpen_lt continuous_const L.continuous)), ⟨hz, Or.inr hl⟩,
    ((convex_ball _ _).starConvex hz).inter ?_⟩
  intro y hy a b ha hb hab
  rcases hb.eq_or_lt with rfl | hb'
  · rw [add_zero] at hab
    rw [hab, one_smul, zero_smul, add_zero]
    exact Or.inr hl
  refine or_iff_not_imp_left.mpr fun h => ?_
  have hsum : a • z + b • y ∈ P := not_not.mp h
  have hym : y ∈ P := (P.smul_mem_iff hb'.ne').mp
    ((P.add_mem_iff_right (P.smul_mem a hp)).mp hsum)
  have hy' : 0 < L y := hy.resolve_left (fun hn => hn hym)
  change 0 < L (a • z + b • y)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact add_pos_of_nonneg_of_pos (mul_nonneg ha hl.le) (mul_pos hb' hy')

/-- Two open star-convex charts of the punctured unit ball, with
connected nonempty overlap. -/
theorem ts_domain :
    ∃ (V W : Set E3) (a b : E3), IsOpen V ∧ IsOpen W ∧ a ∈ V ∧ b ∈ W ∧
      StarConvex ℝ a V ∧ StarConvex ℝ b W ∧ IsConnected (V ∩ W) ∧
      V ∪ W = ball (0 : E3) 1 \ {0} := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one 0
  have hne := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  let P := ℝ ∙ e
  let L : E3 →L[ℝ] ℝ := innerSL ℝ e
  have hL : L e = 1 := by
    change ⟪e,e⟫ = 1
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  let a := (1 / 2 : ℝ) • e
  have ha : a ∈ ball (0 : E3) 1 := by
    rw [mem_ball_zero_iff]
    norm_num [a, norm_smul, he]
  have hb : -a ∈ ball (0 : E3) 1 := by simpa [mem_ball_zero_iff] using ha
  have hp : a ∈ P := P.smul_mem _ (Submodule.mem_span_singleton_self e)
  have hl : 0 < L a := by norm_num [a, hL]
  have hl' : 0 < (-L) (-a) := by simpa using hl
  let V := ball (0 : E3) 1 ∩ ((P : Set E3)ᶜ ∪ {x | 0 < L x})
  let W := ball (0 : E3) 1 ∩ ((P : Set E3)ᶜ ∪ {x | 0 < (-L) x})
  obtain ⟨hV,hm,hs⟩ := ts_slit P L ha hp hl
  obtain ⟨hW,hn,ht⟩ := ts_slit P (-L) hb (P.neg_mem hp) hl'
  refine ⟨V,W,a,-a,hV,hW,hm,hn,hs,ht,?_,?_⟩
  · have hi : V ∩ W = ball (0 : E3) 1 ∩ (P : Set E3)ᶜ := by
      ext x
      constructor
      · rintro ⟨⟨hx,h⟩,_,h'⟩
        refine ⟨hx,fun hxp => ?_⟩
        have h₁ : 0 < L x := h.resolve_left fun hh => hh hxp
        have h₂ : 0 < (-L) x := h'.resolve_left fun hh => hh hxp
        exact (not_lt_of_ge h₁.le) (neg_pos.mp h₂)
      · rintro ⟨hx,h⟩
        exact ⟨⟨hx,Or.inl h⟩,hx,Or.inl h⟩
    rw [hi]
    exact ts_axis hne
  · ext x
    constructor
    · rintro (⟨hx,h⟩ | ⟨hx,h⟩) <;> refine ⟨hx,?_⟩ <;> rintro rfl <;>
        simp [P.zero_mem] at h
    · rintro ⟨hx,hx0⟩
      by_cases h : x ∈ P
      · obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp h
        have ht0 : t ≠ 0 := by
          intro hzero
          apply hx0
          simp [hzero]
        rcases lt_or_gt_of_ne ht0 with ht' | ht'
        · exact Or.inr ⟨hx, Or.inr (show 0 < (-L) (t • e) by simpa [hL] using ht')⟩
        · exact Or.inl ⟨hx, Or.inr (show 0 < L (t • e) by simpa [hL] using ht')⟩
      · exact Or.inl ⟨hx, Or.inl h⟩

end RemovableSingularityLean.LocalGeometry
