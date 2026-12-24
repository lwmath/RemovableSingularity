/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.RoundField
public import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Linarith

/-!
# A continuous field on a surface with an attached collar

§3. Represent the product collar by a second coordinate
over the boundary. Truncate the normalization away from the seam
to make it constant near every interior zero. This preserves the
index sign in the original coordinates.
-/

public section

open Set Metric Filter Topology NormedSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

variable {S D Y : Set E3} {X η : E3 → E3} {c : ℝ} {x : E3}

/-- Normalize the field wherever the norm exceeds the positive cutoff.
Near each interior zero this is multiplication by a fixed scalar. -/
@[expose] noncomputable def seamField (X : E3 → E3) (c : ℝ) (x : E3) : E3 :=
  (max c ‖X x‖)⁻¹ • X x

theorem exists_seam_scale (hc : IsCompact Y) (hX : ContinuousOn X Y)
    (hn : ∀ x ∈ Y, X x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Y, c < ‖X x‖ := by
  by_cases h : Y.Nonempty
  · obtain ⟨y, hy, hm⟩ := hc.exists_isMinOn h hX.norm
    have hp := norm_pos_iff.mpr (hn y hy)
    exact ⟨‖X y‖ / 2, half_pos hp, fun _ hx => (half_lt_self hp).trans_le (hm hx)⟩
  exact ⟨1, one_pos, fun x hx => (h ⟨x, hx⟩).elim⟩

theorem seamField_eq (h : c ≤ ‖X x‖) :
    seamField X c x = normalize (X x) := by
  rw [seamField, max_eq_right h]
  rfl

theorem seamField_eq_zero (hc : 0 < c) : seamField X c x = 0 ↔ X x = 0 := by
  rw [seamField, smul_eq_zero, or_iff_right (inv_ne_zero (hc.trans_le (le_max_left _ _)).ne')]

theorem seamField_continuous (hc : 0 < c) (hX : ContinuousOn X D) :
    ContinuousOn (seamField X c) D := by
  have hh : ContinuousOn (fun y => max c ‖X y‖) D :=
    (continuous_const.max continuous_id).comp_continuousOn hX.norm
  exact (hh.inv₀ (fun _ _ => (hc.trans_le (le_max_left _ _)).ne')).smul hX

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The seam modification has the same negative determinant sign in
the original graph chart. The cutoff is independent of the chart. -/
theorem seamField_det_neg (hc : 0 < c) {φ : Plane → E3} {Q : E3 →L[ℝ] Plane}
    (hX : ContinuousAt (X ∘ φ) 0) (hz : X (φ 0) = 0)
    (hd : ContDiffAt ℝ 1 (Q ∘ X ∘ φ) 0)
    (hneg : (fderiv ℝ (Q ∘ X ∘ φ) 0).det < 0) :
    let Z := Q ∘ seamField X c ∘ φ
    Z 0 = 0 ∧ ContDiffAt ℝ 1 Z 0 ∧ (fderiv ℝ Z 0).det < 0 := by
  intro Z
  let V := Q ∘ X ∘ φ
  have hn : ‖(X ∘ φ) 0‖ < c := by rw [Function.comp_apply, hz, norm_zero]; exact hc
  have he : Z =ᶠ[𝓝 0] fun y => c⁻¹ • V y := by
    filter_upwards [hX.norm.eventually (gt_mem_nhds hn)] with y hy
    change Q ((max c ‖X (φ y)‖)⁻¹ • X (φ y)) = _
    change ‖X (φ y)‖ < c at hy
    rw [max_eq_left hy.le, map_smul]
    rfl
  refine ⟨by simp [Z, seamField, hz], (hd.const_smul c⁻¹).congr_of_eventuallyEq he, ?_⟩
  have dh := ((hd.differentiableAt one_ne_zero).hasFDerivAt.const_smul c⁻¹).congr_of_eventuallyEq he
  rw [dh.fderiv]
  change LinearMap.det (c⁻¹ • (fderiv ℝ V 0).toLinearMap) < 0
  rw [LinearMap.det_smul]
  exact mul_neg_of_pos_of_neg (pow_pos (inv_pos.mpr hc) _) hneg

/-- The subspace topology realizes the seam identification of the
compact base with the collar over its boundary. -/
@[expose] def collaredCut (D Y : Set E3) : Set (E3 × ℝ) :=
  D ×ˢ {0} ∪ Y ×ˢ Icc 0 1

/-- At height zero use the modified field of the original surface.
On each collar segment use the interpolation in the foot plane. -/
@[expose] noncomputable def gluedField (X η : E3 → E3) (c : ℝ) (z : E3 × ℝ) : E3 :=
  if z.2 = 0 then seamField X c z.1 else collarVector X η z

theorem gluedField_base (X η : E3 → E3) (c : ℝ) (x : E3) :
    gluedField X η c (x, 0) = seamField X c x := ite_eq_left rfl

theorem gluedField_strip (η : E3 → E3) (h : c ≤ ‖X x‖) (a : ℝ) :
    gluedField X η c (x, a) = collarVector X η (x, a) := by
  by_cases ha : a = 0
  · rw [ha, gluedField_base, seamField_eq h, (collarVector_ends X η x).1]
  exact ite_eq_right ha

theorem gluedField_outer (X η : E3 → E3) (c : ℝ) (x : E3) :
    gluedField X η c (x, 1) = η x := by
  rw [gluedField, ite_eq_right (by exact one_ne_zero), (collarVector_ends X η x).2]

theorem collaredCut_compact (hd : IsCompact D) (hy : IsCompact Y) :
    IsCompact (collaredCut D Y) :=
  (hd.prod isCompact_singleton).union (hy.prod isCompact_Icc)

theorem gluedField_continuous (hd : IsCompact D) (hy : IsCompact Y) (hsub : Y ⊆ D)
    (hc : 0 < c) (hs : ∀ x ∈ Y, c ≤ ‖X x‖) (hX : ContinuousOn X D)
    (hη : ContinuousOn η Y) :
    ContinuousOn (gluedField X η c) (collaredCut D Y) := by
  have hn := fun x hx => norm_pos_iff.mp (hc.trans_le (hs x hx))
  have hbase : ContinuousOn (gluedField X η c) (D ×ˢ ({0} : Set ℝ)) := by
    refine ((seamField_continuous hc hX).comp continuousOn_fst
      (show MapsTo Prod.fst (D ×ˢ ({0} : Set ℝ)) D from fun _ h => h.1)).congr ?_
    exact fun _ h => ite_eq_left h.2
  have hstrip : ContinuousOn (gluedField X η c) (Y ×ˢ Icc 0 1) :=
    ((collarVector_continuous (hX.mono hsub) hη hn).mono
      (prod_mono (Subset.refl _) (subset_univ _))).congr fun z hz => gluedField_strip η (hs _ hz.1) z.2
  exact hbase.union_of_isClosed hstrip (hd.isClosed.prod isClosed_singleton)
    (hy.isClosed.prod isClosed_Icc)

/-- Exact location of all zeros on the union, with disjoint supports
at the original height and at the middle of the collar. -/
theorem gluedField_zeros (hc : 0 < c) (hs : ∀ x ∈ Y, c ≤ ‖X x‖)
    (hη : ∀ x ∈ Y, ‖η x‖ = 1) :
    {z ∈ collaredCut D Y | gluedField X η c z = 0} =
      (fun x => (x, (0 : ℝ))) '' {x ∈ D | X x = 0} ∪
        {z : E3 × ℝ | z.1 ∈ Y ∧ collarVector X η z = 0} ∧
    Disjoint ((fun x => (x, (0 : ℝ))) '' {x ∈ D | X x = 0})
      {z : E3 × ℝ | z.1 ∈ Y ∧ collarVector X η z = 0} := by
  have ha (x) (hx : x ∈ Y) (a : ℝ) (hz : collarVector X η (x, a) = 0) : a = 1 / 2 :=
    ((collarVector_zero (norm_pos_iff.mp (hc.trans_le (hs x hx))) (hη _ hx) a).mp hz).2
  constructor
  · ext ⟨x, a⟩
    constructor
    · rintro ⟨h | h, hz⟩
      · have he : a = 0 := h.2
        subst a
        rw [gluedField_base, seamField_eq_zero hc] at hz
        exact .inl ⟨x, ⟨h.1, hz⟩, rfl⟩
      · rw [gluedField_strip η (hs _ h.1)] at hz
        exact .inr ⟨h.1, hz⟩
    · rintro (⟨y, ⟨hy, h0⟩, he⟩ | ⟨hy, hz⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨.inl ⟨hy, rfl⟩, (gluedField_base _ _ _ _).trans ((seamField_eq_zero hc).mpr h0)⟩
      · have he := ha x hy a hz
        have hm : a ∈ Icc (0 : ℝ) 1 := by rw [he]; constructor <;> norm_num
        exact ⟨.inr ⟨hy, hm⟩, (gluedField_strip η (hs _ hy) a).trans hz⟩
  · rw [disjoint_left]
    rintro _ ⟨x, _, rfl⟩ hz
    exact (by norm_num : (0 : ℝ) ≠ 1 / 2) (ha _ hz.1 0 hz.2)

end RemovableSingularityLean.FiniteGenus
