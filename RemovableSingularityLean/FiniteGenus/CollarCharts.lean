/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.RoundRegular
import Mathlib.Tactic.Linarith

/-!
# Charts across the seam of the attached collar

§3. In coordinates (f,g,s) a base point has f = 0, g ≤ 0
and a = 0. On the strip f = g = 0 and 0 ≤ a ≤ 1. The signed
coordinate g + a unfolds the two pieces. Only the outer edge a = 1
lies on the boundary of the model half-plane.
-/

public section

open Set Filter Topology Module

namespace RemovableSingularityLean.FiniteGenus

local notation "Coord" => ℝ × ℝ × ℝ
local notation "H₂" => EuclideanHalfSpace 2
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private theorem collar_model :
    ∃ i : H₂ → Coord × ℝ, IsEmbedding i ∧
      (∀ q : H₂, (i q).2 = max (1 - q.val 0) 0 ∧
        q.val 0 = 1 - ((i q).1.2.1 + (i q).2) ∧ q.val 1 = (i q).1.2.2) ∧
      ∀ z, z ∈ range i ↔ z.1.1 = 0 ∧
        ((z.1.2.1 ≤ 0 ∧ z.2 = 0) ∨ (z.1.2.1 = 0 ∧ z.2 ∈ Icc 0 1)) := by
  let a : E₂ → Coord × ℝ := fun q =>
    ((0, min (1 - q 0) 0, q 1), max (1 - q 0) 0)
  let b : Coord × ℝ → E₂ := fun z => !₂[1 - (z.1.2.1 + z.2), z.1.2.2]
  have h : Function.LeftInverse b a := by
    intro q
    ext j
    fin_cases j
    · change 1 - (min (1 - q 0) 0 + max (1 - q 0) 0) = q 0
      rw [min_add_max, add_zero, sub_sub_cancel]
    · rfl
  have he : IsEmbedding a := IsEmbedding.of_leftInverse h
    (by unfold b; fun_prop) (by unfold a; fun_prop)
  refine ⟨a ∘ Subtype.val, he.comp IsEmbedding.subtypeVal, ?_, ?_⟩
  · intro q
    exact ⟨rfl, congrArg (fun p : E₂ => p 0) (h q.val).symm, rfl⟩
  intro z
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨rfl, ?_⟩
    rcases le_total (1 - q.val 0) 0 with hq | hq
    · exact .inl ⟨min_le_right _ _, max_eq_right hq⟩
    · exact .inr ⟨min_eq_right hq, le_max_right _ _,
        max_le (sub_le_self _ q.property) zero_le_one⟩
  · rcases z with ⟨⟨u, v, w⟩, t⟩
    change u = 0 ∧ ((v ≤ 0 ∧ t = 0) ∨ (v = 0 ∧ t ∈ Icc (0 : ℝ) 1)) → _
    rintro ⟨rfl, ⟨hv, rfl⟩ | ⟨rfl, ht⟩⟩
    · refine ⟨⟨!₂[1 - v, w], show 0 ≤ 1 - v by linarith⟩, ?_⟩
      change ((0, min (1 - (1 - v)) 0, w), max (1 - (1 - v)) 0) = _
      rw [sub_sub_cancel, min_eq_left hv, max_eq_right hv]
    · refine ⟨⟨!₂[1 - t, w], sub_nonneg.mpr ht.2⟩, ?_⟩
      change ((0, min (1 - (1 - t)) 0, w), max (1 - (1 - t)) 0) = _
      rw [sub_sub_cancel, min_eq_right ht.1, max_eq_left ht.1]

variable {S : Set E3} {g f : E3 → ℝ} {x : E3}
local notation "D" => (Set.ofPred fun y : E3 => y ∈ S ∧ g y ≤ 0)
local notation "Y" => (Set.ofPred fun y : E3 => y ∈ S ∧ g y = 0)

/-- At the center of the chart the unit conormal has coordinates
(0,1,0) in (surface equation, signed coordinate, edge coordinate).
The chart uses a positive constant multiple of g, so the two sides
are distinguished throughout the neighborhood. -/
theorem conormal_coordinates (hs : embedded_surface S) (hx : x ∈ S)
    (hf : defines_surface_at 2 f S x) (hg : ContDiffAt ℝ 1 g x)
    (hn : surfaceProjection hs x (gradient g x) ≠ 0) :
    ∃ (c : ℝ) (Q : E3 →L[ℝ] ℝ) (A : E3 ≃L[ℝ] Coord), 0 < c ∧
      HasStrictFDerivAt (fun y => (f y, c * g y, Q y)) (A : E3 →L[ℝ] Coord) x ∧
      A (outerNormal hs g x) = (0, 1, 0) := by
  let η := outerNormal hs g x
  let L := fderiv ℝ f x
  let c := (fderiv ℝ g x η)⁻¹
  let M := c • fderiv ℝ g x
  obtain ⟨hl, hm⟩ := strict_surface_equation hf
  obtain ⟨_, hL, hpos, _⟩ := outerNormal_outward hs hx hf hn
  have hc : 0 < c := inv_pos.mpr hpos
  have hM : M η = 1 := inv_mul_cancel₀ hpos.ne'
  have ht : Function.Surjective (L.prod M) :=
    transverse_coordinates hm hL (show M η ≠ 0 by rw [hM]; exact one_ne_zero)
  obtain ⟨P, hP⟩ := complete_differential (B := ℝ) ht (by simp [E3, finrank_prod])
  let Q := P - (P η) • M
  have hq (v : E3) : Q v = P v - P η * M v := rfl
  let T := L.prod (M.prod Q)
  have hi : Function.Injective T := by
    intro v w h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (show (L v, M v, Q v) = (L w, M w, Q w) from h)
    obtain ⟨h₃, h₄⟩ := Prod.mk.inj h₂
    rw [hq, hq, h₃] at h₄
    exact hP.1 (Prod.ext (Prod.ext h₁ h₃) (sub_left_inj.mp h₄))
  have hb : Function.Bijective T :=
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T.toLinearMap)
      (by simp [E3, finrank_prod])).mp hi⟩
  let A := (LinearEquiv.ofBijective T.toLinearMap hb).toContinuousLinearEquiv
  have hg' := hg.hasStrictFDerivAt (hg.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  refine ⟨c, Q, A, hc, hl.prodMk ((hg'.const_smul c).prodMk Q.hasStrictFDerivAt), ?_⟩
  change (L η, M η, Q η) = _
  rw [hq, hM, mul_one, sub_self]
  exact Prod.ext hL rfl

private theorem collar_chart {z : collaredCut D Y}
    {F : E3 → Coord} {A : E3 ≃L[ℝ] Coord}
    (hf : HasStrictFDerivAt F (A : E3 →L[ℝ] Coord) z.val.1)
    (hd : ∀ᶠ y in 𝓝 z.val.1,
      (y ∈ D ↔ (F y).1 = 0 ∧ (F y).2.1 ≤ 0) ∧
      (y ∈ Y ↔ (F y).1 = 0 ∧ (F y).2.1 = 0)) :
    ∃ b : OpenPartialHomeomorph (collaredCut D Y) H₂, z ∈ b.source ∧
      ∀ w ∈ b.source, w.val.2 = max (1 - (b w).val 0) 0 ∧
        (b w).val 0 = 1 - ((F w.val.1).2.1 + w.val.2) ∧
        (b w).val 1 = (F w.val.1).2.2 := by
  obtain ⟨i, hi, hiq, him⟩ := collar_model
  let e := (HasStrictFDerivAt.toOpenPartialHomeomorph F hf).prod (OpenPartialHomeomorph.refl ℝ)
  have hx : z.val ∈ e.source := ⟨hf.mem_toOpenPartialHomeomorph_source, mem_univ _⟩
  have hd' : ∀ᶠ y in 𝓝 z.val, y ∈ collaredCut D Y ↔ e y ∈ range i := by
    filter_upwards [(continuousAt_fst (p := z.val)).eventually hd] with y hy
    rw [him]
    change (((y.1 ∈ S ∧ g y.1 ≤ 0) ∧ y.2 = 0) ∨ ((y.1 ∈ S ∧ g y.1 = 0) ∧ y.2 ∈ Icc (0 : ℝ) 1)) ↔
      (F y.1).1 = 0 ∧ (((F y.1).2.1 ≤ 0 ∧ y.2 = 0) ∨ ((F y.1).2.1 = 0 ∧ y.2 ∈ Icc 0 1))
    rw [hy.1, hy.2, and_assoc, and_assoc, and_or_left]
  obtain ⟨b, hb, he⟩ := chart_of_embedded_model_coords hi hx hd'
  refine ⟨b, hb, fun w hw => ?_⟩
  have h := hiq (b w)
  rw [he w hw] at h
  exact h

/-- At each foot point, the local coordinate formulas for the base
and the adjacent part of the strip come from one half-space chart. -/
theorem collar_chart_at_edge (hs : embedded_surface S)
    {z : collaredCut D Y} (hx : z.val.1 ∈ Y)
    (hf : defines_surface_at 2 f S z.val.1) (hg : ContDiffAt ℝ 1 g z.val.1)
    (hn : surfaceProjection hs z.val.1 (gradient g z.val.1) ≠ 0) :
    ∃ (c : ℝ) (Q : E3 →L[ℝ] ℝ) (A : E3 ≃L[ℝ] Coord)
      (b : OpenPartialHomeomorph (collaredCut D Y) H₂),
      0 < c ∧ z ∈ b.source ∧
      HasStrictFDerivAt (fun y => (f y, c * g y, Q y)) (A : E3 →L[ℝ] Coord) z.val.1 ∧
      A (outerNormal hs g z.val.1) = (0, 1, 0) ∧
      ∀ w ∈ b.source, w.val.2 = max (1 - (b w).val 0) 0 ∧
        (b w).val 0 = 1 - (c * g w.val.1 + w.val.2) ∧ (b w).val 1 = Q w.val.1 := by
  obtain ⟨c, Q, A, hc, hd, he⟩ := conormal_coordinates hs hx.1 hf hg hn
  have h : ∀ᶠ y in 𝓝 z.val.1, (y ∈ D ↔ f y = 0 ∧ c * g y ≤ 0) ∧
      (y ∈ Y ↔ f y = 0 ∧ c * g y = 0) := by
    filter_upwards [hf.2.2] with y hy
    have hm : c * g y ≤ 0 ↔ g y ≤ 0 := by
      simpa only [mul_zero] using
        (show c * g y ≤ c * 0 ↔ g y ≤ 0 from mul_le_mul_iff_right₀ hc)
    simp only [hy, hm, mul_eq_zero, hc.ne', false_or, iff_self, and_self]
  obtain ⟨b, hb, hcoord⟩ := collar_chart (z := z) hd h
  exact ⟨c, Q, A, b, hc, hb, hd, he, hcoord⟩

/-- The subspace union is a surface with boundary even at height zero.
The edge of the original cut has become interior to this surface. -/
theorem charted_collaredCut (hs : embedded_surface S)
    (hg : ∀ x ∈ D, ContDiffAt ℝ 1 g x)
    (hn : ∀ x ∈ Y, surfaceProjection hs x (gradient g x) ≠ 0) :
    ∃ C : ChartedSpace H₂ (collaredCut D Y), ∀ b ∈ C.atlas,
      ∀ w ∈ b.source, (b w).val 0 = 0 ↔ w.val.2 = 1 := by
  suffices hh : ∀ z : collaredCut D Y,
      ∃ b : OpenPartialHomeomorph (collaredCut D Y) H₂, z ∈ b.source ∧
        ∀ w ∈ b.source, w.val.2 = max (1 - (b w).val 0) 0 by
    choose b hb h using hh
    refine ⟨⟨range b, b, hb, fun x => mem_range_self x⟩, ?_⟩
    rintro _ ⟨x, rfl⟩ w hw
    rw [h x w hw]
    rcases le_total 0 (1 - (b x w).val 0) with hp | hp
    · rw [max_eq_left hp]
      constructor <;> intro he <;> linarith
    · rw [max_eq_right hp]
      constructor <;> intro he <;> linarith
  intro z
  let x := z.val.1
  have hx : x ∈ D := z.property.elim (fun h => h.1) (fun h => ⟨h.1.1, h.1.2.le⟩)
  obtain ⟨f, hf⟩ := hs _ hx.1
  rcases hx.2.eq_or_lt with he | hlt
  · obtain ⟨_, _, _, b, _, hb, _, _, h⟩ :=
      collar_chart_at_edge (z := z) hs ⟨hx.1, he⟩ hf (hg _ hx) (hn _ ⟨hx.1, he⟩)
    exact ⟨b, hb, fun w hw => (h w hw).1⟩
  · obtain ⟨hl, hm⟩ := strict_surface_equation hf
    let L := fderiv ℝ f x
    have hsL : Function.Surjective L := by
      obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
        by_contra hn'
        exact hm (ContinuousLinearMap.ext fun v => Classical.byContradiction fun h => hn' ⟨v, h⟩)
      exact fun r => ⟨(r / L v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
    obtain ⟨Q, hQ⟩ := complete_differential (B := ℝ × ℝ) hsL (by simp [E3, finrank_prod])
    let A := (LinearEquiv.ofBijective (L.prod Q).toLinearMap hQ).toContinuousLinearEquiv
    let c : ℝ × ℝ := (-1, 0) - Q x
    have he : HasStrictFDerivAt (fun y => (f y, Q y + c)) (A : E3 →L[ℝ] Coord) x :=
      hl.prodMk (Q.hasStrictFDerivAt.add_const c)
    have hc : Continuous (fun y => (Q y + c).1) := by fun_prop
    have hp : (Q x + c).1 < 0 := by simp [c]
    obtain ⟨b, hb, h⟩ := collar_chart (z := z) he (by
      filter_upwards [hf.2.2, (hg _ hx).continuousAt.eventually (gt_mem_nhds hlt),
        hc.continuousAt.eventually (gt_mem_nhds hp)] with y hy hv hw
      rw [hy, and_iff_left hv.le, and_iff_left hw.le, iff_self, true_and]
      exact iff_of_false (fun h => hv.ne h.2) (fun h => hw.ne h.2))
    exact ⟨b, hb, fun w hw => (h w hw).1⟩

end RemovableSingularityLean.FiniteGenus
