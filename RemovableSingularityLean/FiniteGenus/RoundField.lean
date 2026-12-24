/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.RoundCut
public import RemovableSingularityLean.FiniteGenus.FieldCollar
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# The outward conormal of the rounded domain

§3. Compute the projected gradient of the explicit rounding
function. Throughout the part replacing a corner it belongs to
the positive cone of the two outward fields. On each unmodified
face its normalization agrees with the original conormal.
-/

public section

open Set Metric Filter Topology NormedSpace InnerProductSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

variable {S : Set E3} {u : E3 → ℝ} {x : E3} {t R δ : ℝ}

local notation "rad" => (fun y : E3 => dist y 0)

/-- The differential is computed with unnormalized gradients first.
The positive norm factors are restored before taking the unit normal. -/
theorem projected_rounded_gradient (hs : embedded_surface S)
    (hu : DifferentiableAt ℝ u x) (hx : x ≠ 0) :
    let a := 2 * max (δ - (u x - t)) 0 * ‖gradient u x‖
    let b := 2 * max (δ - (R - dist x 0)) 0 * ‖gradient rad x‖
    surfaceProjection hs x (gradient (roundedCut u t R δ) x) =
      a • cutField hs u 1 x + b • cutField hs rad (-1) x := by
  intro a b
  have he := (roundedCut_derivative (δ := δ) (R := R) (t := t) hu hx).fderiv
  have hnorm (v : E3) : ‖v‖ • surfaceProjection hs x (NormedSpace.normalize v) =
      surfaceProjection hs x v := by
    rw [← map_smul, norm_smul_normalize]
  rw [gradient, he]
  simp only [map_add, map_smul, map_neg]
  unfold a b
  simp only [cutField, neg_neg, one_smul, neg_one_smul, smul_neg, mul_smul, hnorm]
  rfl

private theorem field_forces_gradient (hs : embedded_surface S) {ε : ℝ}
    (hX : cutField hs u ε x ≠ 0) : 0 < ‖gradient u x‖ := by
  apply norm_pos_iff.mpr
  intro h
  exact hX (by simp [cutField, h])

private theorem projected_eq_normal {v w : E3} {a : ℝ} (ha : 0 < a) (hv : v ≠ 0)
    (he : w = a • v) :
    w ≠ 0 ∧ NormedSpace.normalize w = NormedSpace.normalize v := by
  rw [he, normalize_smul_of_pos ha]
  exact ⟨smul_ne_zero ha.ne' hv, rfl⟩

theorem rounded_level_normal (hs : embedded_surface S)
    (hu : DifferentiableAt ℝ u x) (hx : x ≠ 0) (hδ : 0 < δ)
    (he : u x = t) (hd : δ ≤ R - dist x 0) (hX : cutField hs u 1 x ≠ 0) :
    let F := surfaceProjection hs x (gradient (roundedCut u t R δ) x)
    F ≠ 0 ∧ NormedSpace.normalize F = NormedSpace.normalize (cutField hs u 1 x) := by
  intro F
  apply projected_eq_normal (mul_pos (mul_pos two_pos hδ) (field_forces_gradient hs hX)) hX
  unfold F
  rw [projected_rounded_gradient hs hu hx]
  simp only [he, sub_self, sub_zero, max_eq_right (sub_nonpos.mpr hd), max_eq_left hδ.le,
    mul_zero, zero_mul, zero_smul, add_zero]

theorem rounded_rim_normal (hs : embedded_surface S)
    (hu : DifferentiableAt ℝ u x) (hx : x ≠ 0) (hδ : 0 < δ)
    (he : dist x 0 = R) (hd : δ ≤ u x - t) (hB : cutField hs rad (-1) x ≠ 0) :
    let F := surfaceProjection hs x (gradient (roundedCut u t R δ) x)
    F ≠ 0 ∧ NormedSpace.normalize F = NormedSpace.normalize (cutField hs rad (-1) x) := by
  intro F
  apply projected_eq_normal (mul_pos (mul_pos two_pos hδ) (field_forces_gradient hs hB)) hB
  unfold F
  rw [projected_rounded_gradient hs hu hx]
  simp only [he, sub_self, sub_zero, max_eq_right (sub_nonpos.mpr hd), max_eq_left hδ.le,
    mul_zero, zero_mul, zero_smul, zero_add]

private theorem pair_pos_ne {v w : E3} (h : 0 < ⟪v, w⟫) : v ≠ 0 := by
  intro he
  rw [he, inner_zero_left] at h
  exact lt_irrefl _ h

private theorem rounded_corner_normal (hs : embedded_surface S)
    (hu : DifferentiableAt ℝ u x) (hx : x ≠ 0)
    (hδ : 0 < δ) (hf : roundedCut u t R δ x = 0)
    {w : E3} (h₁ : 0 < ⟪cutField hs u 1 x, w⟫) (h₂ : 0 < ⟪cutField hs rad (-1) x, w⟫) :
    let F := surfaceProjection hs x (gradient (roundedCut u t R δ) x)
    F ≠ 0 ∧ 0 < ⟪NormedSpace.normalize F, w⟫ := by
  intro F
  have ha := field_forces_gradient hs (pair_pos_ne h₁)
  have hb := field_forces_gradient hs (pair_pos_ne h₂)
  have hp : 0 < ⟪F, w⟫ := by
    unfold F
    rw [projected_rounded_gradient hs hu hx]
    simp only [inner_add_left, real_inner_smul_left]
    have hn := (roundedCut_strict (u := u) (x := x) (t := t) (R := R) hδ)
    rcases lt_or_ge (u x - t) δ with h | h
    · have hpos := (sub_pos.mpr h).trans_le (le_max_left _ 0)
      exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (mul_pos two_pos hpos) ha) h₁)
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_max_right _ _)) hb.le) h₂.le)
    · have hd : R - dist x 0 < δ := lt_of_not_ge fun hd => (hn h hd).ne hf
      have hpos := (sub_pos.mpr hd).trans_le (le_max_left _ 0)
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_max_right _ _)) ha.le) h₁.le)
        (mul_pos (mul_pos (mul_pos two_pos hpos) hb) h₂)
  refine ⟨pair_pos_ne hp, ?_⟩
  rw [NormedSpace.normalize, real_inner_smul_left]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (pair_pos_ne hp))) hp

/-- The actual boundary and unit conormal, at every sufficiently small
rounding scale. In the retained arcs the conormal agrees on a whole
neighborhood with the original radial one. -/
theorem rounded_boundary_faces (hs : embedded_surface S)
    (h0 : (0 : E3) ∉ S) (hR : 0 < R) (hr : regular_radius S 0 R)
    (ht : regular_height S 0 R u t) (hc : IsCompact (superlevel S 0 R u t))
    (hu : ∀ x ∈ S ∩ closedBall (0 : E3) R, ContDiffAt ℝ 1 u x)
    (hN : ∀ x ∈ S ∩ closedBall (0 : E3) R,
      ContDiffAt ℝ 1 (NormedSpace.normalize ∘ gradient u) x)
    (hoff : ∀ x ∈ surface_critical S 0 R u, dist x 0 < R) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d →
      let X := cutField hs u 1
      let F := fun x => surfaceProjection hs x (gradient (roundedCut u t R δ) x)
      let Y := {x ∈ S | roundedCut u t R δ x = 0}
      (∀ x ∈ Y, X x ≠ 0 ∧ F x ≠ 0) ∧
        boundary_faces hs R X (NormedSpace.normalize ∘ F) Y ∧
        ∀ x ∈ surface_critical S 0 R u, t ≤ u x → roundedCut u t R δ x < 0 := by
  let X := cutField hs u 1
  let B := cutField hs rad (-1)
  have hc' : ContinuousOn u (superlevel S 0 R u t) :=
    fun x hx => (hu x hx.1).continuousAt.continuousWithinAt
  obtain ⟨d, hd, hstrip⟩ := corner_strip
    (P := fun x => ∃ w, 0 < ⟪X x, w⟫ ∧ 0 < ⟪B x, w⟫) hc hc' (by
      intro x hx hdist he
      obtain ⟨w, hw⟩ := corner_common_direction hs hR hr ht hx hdist he
        (hN x ⟨hx, mem_closedBall.mpr hdist.le⟩)
      exact hw.mono fun _ hy => ⟨w, hy⟩)
  refine ⟨d, hd, ?_⟩
  intro δ hδ hsmall X' F Y
  have hxY (x) (hx : x ∈ Y) : x ∈ S ∩ closedBall (0 : E3) R :=
    (roundedCut_subset hδ (show x ∈ {y ∈ S | roundedCut u t R δ y ≤ 0} from
      ⟨hx.1, hx.2.le⟩)).1
  have hoff' (x) (hx : x ∈ S) (he : dist x 0 = R) : X x ≠ 0 := by
    have hm : x ∈ S ∩ closedBall (0 : E3) R := ⟨hx, mem_closedBall.mpr he.le⟩
    exact fun h => (hoff x ((cutField_zero_iff (u := u) hs hm one_ne_zero).mp h)).ne he
  have hcase : ∀ x ∈ Y, (X x ≠ 0 ∧ F x ≠ 0) ∧
      ((∃ w, 0 < ⟪X x, w⟫ ∧ 0 < ⟪NormedSpace.normalize (F x), w⟫) ∨
      (x ∈ S ∧ dist x 0 = R ∧
        ∀ᶠ y in 𝓝 x, (y ∈ Y ↔ y ∈ S ∧ dist y 0 = R) ∧
          (y ∈ Y → NormedSpace.normalize (F y) = NormedSpace.normalize (B y)))) := by
    intro x hx
    have hm := hxY _ hx
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx.1)
    have hux := hu x hm
    have hux' := hux.differentiableAt one_ne_zero
    rcases lt_or_ge δ (u x - t) with ha | ha
    · have hdist := (roundedCut_on_rim_side (R := R) hδ ha.le).mp hx.2
      have hb := (rim_radial_regular hs hR hr hx.1 hdist).2
      refine ⟨⟨hoff' x hx.1 hdist, (rounded_rim_normal hs hux' hx0 hδ hdist ha.le hb).1⟩,
        .inr ⟨hx.1, hdist, ?_⟩⟩
      filter_upwards [(hux.continuousAt.sub continuousAt_const).eventually (lt_mem_nhds ha)]
        with y hy
      have hiff := roundedCut_on_rim_side (R := R) (x := y) (t := t) (u := u) hδ hy.le
      refine ⟨and_congr_right fun _ => hiff, fun hyY => ?_⟩
      have hyr := hiff.mp hyY.2
      have hy0 : y ≠ 0 := fun h => h0 (h ▸ hyY.1)
      exact (rounded_rim_normal hs ((hu _ (hxY _ hyY)).differentiableAt one_ne_zero) hy0 hδ
        hyr hy.le (rim_radial_regular hs hR hr hyY.1 hyr).2).2
    rcases le_total δ (R - dist x 0) with hb | hb
    · have hlevel := (roundedCut_on_level_side (u := u) (t := t) hδ hb).mp hx.2
      obtain ⟨f, hf⟩ := hs _ hx.1
      have hn : X x ≠ 0 := (cutField_outward hs ht hm hlevel hf).1
      obtain ⟨hF, hF'⟩ := rounded_level_normal hs hux' hx0 hδ hlevel hb hn
      have hp : 0 < ⟪X x, X x⟫ := by
        rw [real_inner_self_eq_norm_sq]
        exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)
      refine ⟨⟨hn, hF⟩, .inl ⟨X x, hp, ?_⟩⟩
      change NormedSpace.normalize (F x) = NormedSpace.normalize (X x) at hF'
      rw [hF', NormedSpace.normalize, real_inner_smul_left]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn)) hp
    · have hmem : x ∈ superlevel S 0 R u t := roundedCut_subset hδ
        (show x ∈ {y ∈ S | roundedCut u t R δ y ≤ 0} from ⟨hx.1, hx.2.le⟩)
      obtain ⟨w, hw, hw'⟩ := hstrip x hmem (ha.trans hsmall) (hb.trans hsmall)
      obtain ⟨hF, hF'⟩ := rounded_corner_normal hs hux' hx0 hδ hx.2 hw hw'
      exact ⟨⟨pair_pos_ne hw, hF⟩, .inl ⟨w, hw, hF'⟩⟩
  refine ⟨fun x hx => (hcase x hx).1, fun x hx => (hcase x hx).2, ?_⟩
  intro x hx hu'
  have hz : X x = 0 := (cutField_zero_iff hs hx.1 one_ne_zero).mpr hx
  have hmem : x ∈ superlevel S 0 R u t := ⟨hx.1, hu'⟩
  have ho : δ ≤ u x - t ∨ δ ≤ R - dist x 0 := by
    by_contra! h
    obtain ⟨_, hw, _⟩ := hstrip x hmem (h.1.le.trans hsmall) (h.2.le.trans hsmall)
    exact pair_pos_ne hw hz
  exact lt_of_le_of_ne (roundedCut_unchanged hδ hmem ho)
    (fun h => (hcase x ⟨hx.1.1, h⟩).1.1 hz)

end RemovableSingularityLean.FiniteGenus
