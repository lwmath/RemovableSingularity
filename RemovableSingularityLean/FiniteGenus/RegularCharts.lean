/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.Foundations.Genus
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.Linarith

/-!
# Topological charts on regular surfaces and cuts

§3. In a regular coordinate system a surface cut by one
inequality is a half-plane. Two transverse inequalities give a quadrant.
Both admit charts with the model used by the genus definition.
-/

public section

open Set Topology Filter

namespace RemovableSingularityLean.FiniteGenus

section Restriction

variable {N Y H : Type*} [TopologicalSpace N] [TopologicalSpace Y] [TopologicalSpace H]
    {D : Set N} {i : H → Y}

/-- Restrict an ambient chart along an embedded model, on a neighborhood
where the model describes membership in the cut. -/
theorem chart_of_embedded_model_coords [Nonempty H] (hi : IsEmbedding i)
    {x : D} {e : OpenPartialHomeomorph N Y} (hx : x.val ∈ e.source)
    (hd : ∀ᶠ y in 𝓝 x.val, y ∈ D ↔ e y ∈ range i) :
    ∃ b : OpenPartialHomeomorph D H, x ∈ b.source ∧
      ∀ w ∈ b.source, i (b w) = e w.val := by
  let U := {y | y ∈ D ↔ e y ∈ range i}
  let a := e.restr U
  have hx' : x.val ∈ a.source := by
    rw [show a = e.restr U from rfl, OpenPartialHomeomorph.restr_source]
    exact ⟨hx, mem_interior_iff_mem_nhds.mpr hd⟩
  have ha (y) (hy : y ∈ a.source) : y ∈ D ↔ a y ∈ range i := by
    rw [show a = e.restr U from rfl, OpenPartialHomeomorph.restr_source] at hy
    exact show y ∈ U from interior_subset hy.2
  let V := (Subtype.val : D → N) ⁻¹' a.source
  have ho : IsOpen V := a.open_source.preimage continuous_subtype_val
  have : Nonempty V := ⟨⟨x, hx'⟩⟩
  let j : V → a.source := fun z => ⟨z.val.val, z.property⟩
  have hj : IsEmbedding j := by
    apply (IsEmbedding.of_comp_iff (g := (Subtype.val : a.source → N)) IsEmbedding.subtypeVal).mp
    exact (show IsEmbedding (Subtype.val : D → N) from IsEmbedding.subtypeVal).comp
      (show IsEmbedding (Subtype.val : V → D) from IsEmbedding.subtypeVal)
  choose g hg using fun z : V => (ha z.val.val z.property).mp z.val.property
  have hge : i ∘ g = (a.source.domRestrict a) ∘ j := funext hg
  have hgi : IsEmbedding g := by
    apply (IsEmbedding.of_comp_iff hi).mp
    rw [hge]
    exact a.isOpenEmbedding_restrict.toIsEmbedding.comp hj
  have hgr : range g = i ⁻¹' a.target := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      change i (g w) ∈ a.target
      rw [hg]
      exact a.map_source w.property
    · intro hz
      have hy := a.map_target (show i z ∈ a.target from hz)
      have hd' := (ha _ hy).mpr ⟨z, (a.right_inv hz).symm⟩
      let w : V := ⟨⟨a.symm (i z), hd'⟩, hy⟩
      exact ⟨w, hi.injective ((hg w).trans (a.right_inv hz))⟩
  have hgo : IsOpenEmbedding g := ⟨hgi, hgr.symm ▸ a.open_target.preimage hi.continuous⟩
  refine ⟨(hgo.toOpenPartialHomeomorph g).lift_openEmbedding
    ho.isOpenEmbedding_subtypeVal, ?_⟩
  constructor
  · rw [OpenPartialHomeomorph.lift_openEmbedding_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_source]
    exact ⟨⟨x, hx'⟩, mem_univ _, rfl⟩
  · intro w hw
    rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hw
    obtain ⟨z, _, rfl⟩ := hw
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    exact hg z

/-- Restrict an ambient chart along an embedded model, on a neighborhood
where the model describes membership in the cut. -/
theorem chart_of_embedded_model [Nonempty H] (hi : IsEmbedding i)
    {x : D} {e : OpenPartialHomeomorph N Y} (hx : x.val ∈ e.source)
    (hd : ∀ᶠ y in 𝓝 x.val, y ∈ D ↔ e y ∈ range i) :
    ∃ b : OpenPartialHomeomorph D H, x ∈ b.source := by
  obtain ⟨b, hb, _⟩ := chart_of_embedded_model_coords hi hx hd
  exact ⟨b, hb⟩

/-- Only topological charts are needed to invoke the cut-genus
definition. No differentiability across a rounded corner is asserted. -/
theorem charted_space_of_cut_charts
    (h : ∀ x : D, ∃ b : OpenPartialHomeomorph D H, x ∈ b.source) :
    Nonempty (ChartedSpace H D) := by
  choose b hb using h
  exact ⟨⟨range b, b, hb, fun x => mem_range_self x⟩⟩

end Restriction

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "H₂" => EuclideanHalfSpace 2
local notation "Coord" => ℝ × ℝ × ℝ

private theorem half_plane_model :
    ∃ i : H₂ → Coord, IsEmbedding i ∧ ∀ z, z ∈ range i ↔ z.1 = 0 ∧ 0 ≤ z.2.1 := by
  let f : E₂ → Coord := fun q => (0, q 0, q 1)
  let g : Coord → E₂ := fun z => !₂[z.2.1, z.2.2]
  have hgf : Function.LeftInverse g f := by
    intro q
    ext j
    fin_cases j <;> rfl
  have he : IsEmbedding f := IsEmbedding.of_leftInverse hgf
    (by unfold g; fun_prop) (by unfold f; fun_prop)
  refine ⟨f ∘ Subtype.val, he.comp IsEmbedding.subtypeVal, ?_⟩
  rintro ⟨x, y, z⟩
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨(congrArg Prod.fst hw).symm, by
      change 0 ≤ y
      have hy : w.val 0 = y := congrArg (fun z : Coord => z.2.1) hw
      exact hy ▸ w.property⟩
  · rintro ⟨hx, hy⟩
    change x = 0 at hx
    subst x
    exact ⟨⟨!₂[y,z], hy⟩, rfl⟩

/-- The diagonal of the quadrant maps to the central half-line. -/
private theorem corner_model :
    ∃ i : H₂ → Coord, IsEmbedding i ∧
      ∀ z, z ∈ range i ↔ z.1 = 0 ∧ 0 ≤ z.2.1 ∧ 0 ≤ z.2.2 := by
  obtain ⟨i, hi, him⟩ := half_plane_model
  let f : Coord → Coord := fun z =>
    (z.1, z.2.1 + max z.2.2 0, z.2.1 + max (-z.2.2) 0)
  let g : Coord → Coord := fun z => (z.1, min z.2.1 z.2.2, z.2.1 - z.2.2)
  have hg : Function.LeftInverse g f := by
    rintro ⟨x, y, z⟩
    rcases le_total 0 z with h | h
    · simp [f, g, max_eq_left h, max_eq_right (neg_nonpos.mpr h), min_eq_right
        (show y ≤ y + z by linarith)]
    · simp [f, g, max_eq_right h, max_eq_left (neg_nonneg.mpr h),
        min_eq_left (show y ≤ y + -z by linarith)]
  have he : IsEmbedding f := IsEmbedding.of_leftInverse hg
    (by unfold g; fun_prop) (by unfold f; fun_prop)
  refine ⟨f ∘ i, he.comp hi, ?_⟩
  rintro ⟨x, y, z⟩
  constructor
  · rintro ⟨w, hw⟩
    have h := (him _).mp (mem_range_self w)
    have hx : (i w).1 = x := congrArg Prod.fst hw
    have hy : (i w).2.1 + max (i w).2.2 0 = y := congrArg (fun z : Coord => z.2.1) hw
    have hz : (i w).2.1 + max (-(i w).2.2) 0 = z := congrArg (fun z : Coord => z.2.2) hw
    exact ⟨hx.symm.trans h.1, hy ▸ add_nonneg h.2 (le_max_right _ _),
      hz ▸ add_nonneg h.2 (le_max_right _ _)⟩
  · rintro ⟨hx, hy, hz⟩
    obtain ⟨w, hw⟩ := (him (g (x, y, z))).mpr ⟨hx, le_min hy hz⟩
    refine ⟨w, ?_⟩
    rw [Function.comp_apply, hw]
    rcases le_total y z with h | h
    · simp [f, g, min_eq_left h, max_eq_right (sub_nonpos.mpr h),
        max_eq_left (sub_nonneg.mpr h)]
    · simp [f, g, min_eq_right h, max_eq_left (sub_nonneg.mpr h),
        max_eq_right (sub_nonpos.mpr h)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} {x : D} {F : E → Coord} {L : E ≃L[ℝ] Coord}

/-- A regular defining function and a transverse boundary coordinate
describe a chart for the compact annulus. -/
theorem chart_of_regular_cut (hf : HasStrictFDerivAt F (L : E →L[ℝ] Coord) x.val)
    (hd : ∀ᶠ y in 𝓝 x.val, y ∈ D ↔ (F y).1 = 0 ∧ 0 ≤ (F y).2.1) :
    ∃ b : OpenPartialHomeomorph D H₂, x ∈ b.source := by
  obtain ⟨i, hi, him⟩ := half_plane_model
  apply chart_of_embedded_model hi hf.mem_toOpenPartialHomeomorph_source
  exact hd.mono fun y hy => hy.trans (him (F y)).symm

/-- At the intersection with the outer boundary, the two transverse
inequalities give a topological surface with boundary. -/
theorem chart_of_regular_corner (hf : HasStrictFDerivAt F (L : E →L[ℝ] Coord) x.val)
    (hd : ∀ᶠ y in 𝓝 x.val, y ∈ D ↔ (F y).1 = 0 ∧ 0 ≤ (F y).2.1 ∧ 0 ≤ (F y).2.2) :
    ∃ b : OpenPartialHomeomorph D H₂, x ∈ b.source := by
  obtain ⟨i, hi, him⟩ := corner_model
  apply chart_of_embedded_model hi hf.mem_toOpenPartialHomeomorph_source
  exact hd.mono fun y hy => hy.trans (him (F y)).symm

end RemovableSingularityLean.FiniteGenus
