/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.Superlevel

/-!
# The boundary faces of a regular superlevel

§3. Use the two margins as coordinates at a corner. At a
point with fewer active constraints, complete their differentials by
linear coordinates translated to be strictly positive near that point.
The minimum of the two coordinates is the half-space coordinate. Thus
the boundary in every chart is exactly the union of the two faces.
-/

public section

open Set Metric Filter Topology Module

namespace RemovableSingularityLean.FiniteGenus

local notation "Coord" => ℝ × ℝ × ℝ
local notation "H₂" => EuclideanHalfSpace 2
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private theorem quadrant_faces :
    ∃ i : H₂ → Coord, IsEmbedding i ∧
      (∀ w : H₂, w.val 0 = 0 ↔ (i w).2.1 = 0 ∨ (i w).2.2 = 0) ∧
      ∀ z, z ∈ range i ↔ z.1 = 0 ∧ 0 ≤ z.2.1 ∧ 0 ≤ z.2.2 := by
  let a : E₂ → Coord := fun q => (0, q 0 + max (q 1) 0, q 0 + max (-q 1) 0)
  let b : Coord → E₂ := fun z => !₂[min z.2.1 z.2.2, z.2.1 - z.2.2]
  have h : Function.LeftInverse b a := by
    intro q
    ext j
    rcases le_total 0 (q 1) with ht | ht
    · fin_cases j <;> simp [a, b, max_eq_left ht, max_eq_right (neg_nonpos.mpr ht),
        min_eq_right (le_add_of_nonneg_right ht : q 0 ≤ q 0 + q 1)]
    · fin_cases j <;> simp [a, b, max_eq_right ht, max_eq_left (neg_nonneg.mpr ht),
        min_eq_left (le_add_of_nonneg_right (neg_nonneg.mpr ht) : q 0 ≤ q 0 + -q 1)]
  have he : IsEmbedding a := IsEmbedding.of_leftInverse h
    (by unfold b; fun_prop) (by unfold a; fun_prop)
  have hn (w : H₂) : 0 ≤ (a w.val).2.1 ∧ 0 ≤ (a w.val).2.2 :=
    ⟨add_nonneg w.property (le_max_right _ _), add_nonneg w.property (le_max_right _ _)⟩
  refine ⟨a ∘ Subtype.val, he.comp IsEmbedding.subtypeVal, ?_, ?_⟩
  · intro w
    have hu : w.val 0 = min (a w.val).2.1 (a w.val).2.2 :=
      congrArg (fun q : E₂ => q 0) (h w.val).symm
    rw [hu, min_eq_iff]
    exact ⟨Or.imp And.left And.left,
      Or.imp (fun hy => ⟨hy, hy.le.trans (hn w).2⟩) (fun hz => ⟨hz, hz.le.trans (hn w).1⟩)⟩
  intro z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨rfl, hn w⟩
  · rcases z with ⟨x, y, z⟩
    change x = 0 ∧ 0 ≤ y ∧ 0 ≤ z → _
    rintro ⟨rfl, hy, hz⟩
    refine ⟨⟨!₂[min y z, y - z], le_min hy hz⟩, ?_⟩
    change (0, min y z + max (y - z) 0, min y z + max (-(y - z)) 0) = ((0 : ℝ), y, z)
    rw [neg_sub]
    rcases le_total y z with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
        add_zero, add_sub_cancel]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
        add_zero, add_sub_cancel]

variable {D : Set E3} {x : D} {B : E3 → Prop}

private theorem chart_with_faces {F : E3 → Coord} {A : E3 ≃L[ℝ] Coord}
    (hf : HasStrictFDerivAt F (A : E3 →L[ℝ] Coord) x.val)
    (hd : ∀ᶠ y in 𝓝 x.val,
      (y ∈ D ↔ (F y).1 = 0 ∧ 0 ≤ (F y).2.1 ∧ 0 ≤ (F y).2.2) ∧
      ((F y).2.1 = 0 ∨ (F y).2.2 = 0 ↔ B y)) :
    ∃ b : OpenPartialHomeomorph D H₂, x ∈ b.source ∧
      ∀ w ∈ b.source, (b w).val 0 = 0 ↔ B w.val := by
  obtain ⟨i, hi, hface, him⟩ := quadrant_faces
  obtain ⟨b, hb, hc⟩ := chart_of_embedded_model_coords (x := x) hi
    hf.mem_toOpenPartialHomeomorph_source (hd.mono fun y hy => hy.1.trans (him (F y)).symm)
  let U := {w : D | (F w.val).2.1 = 0 ∨ (F w.val).2.2 = 0 ↔ B w.val}
  have hu : U ∈ 𝓝 x := (continuous_subtype_val.tendsto x).eventually
    (hd.mono fun _ hy => hy.2)
  refine ⟨b.restr U, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restr_source]
    exact ⟨hb, mem_interior_iff_mem_nhds.mpr hu⟩
  intro w hw
  rw [OpenPartialHomeomorph.restr_source] at hw
  have he : i (b w) = F w.val := hc _ hw.1
  have h := hface (b w)
  rw [he] at h
  exact h.trans (show w ∈ U from interior_subset hw.2)

private theorem one_face_chart {f g : E3 → ℝ} {L M : E3 →L[ℝ] ℝ}
    (hf : HasStrictFDerivAt f L x.val) (hg : HasStrictFDerivAt g M x.val)
    (hr : Function.Surjective (L.prod M))
    (hd : ∀ᶠ y in 𝓝 x.val, (y ∈ D ↔ f y = 0 ∧ 0 ≤ g y) ∧ (g y = 0 ↔ B y)) :
    ∃ b : OpenPartialHomeomorph D H₂, x ∈ b.source ∧
      ∀ w ∈ b.source, (b w).val 0 = 0 ↔ B w.val := by
  obtain ⟨Q, hQ⟩ := complete_differential (B := ℝ) hr (by simp [E3, finrank_prod])
  let A := (LinearEquiv.ofBijective ((L.prod M).prod Q).toLinearMap hQ).toContinuousLinearEquiv
  let i := ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ
  let c := 1 - Q x.val
  have he : HasStrictFDerivAt (fun y => (f y, g y, Q y + c))
      (A.trans i : E3 →L[ℝ] Coord) x.val :=
    i.toContinuousLinearMap.hasStrictFDerivAt.comp x.val
      ((hf.prodMk hg).prodMk (Q.hasStrictFDerivAt.add_const c))
  have hp : 0 < Q x.val + c := by simp [c]
  apply chart_with_faces he
  filter_upwards [hd, (Q.continuous.add continuous_const).continuousAt.eventually
    (lt_mem_nhds hp)] with y hy hy'
  have hpos : 0 < Q y + c := hy'
  simpa only [hpos.le, and_true, hpos.ne', or_false] using hy

/-- The superlevel admits an atlas whose boundary is the full level
face together with the retained outer rim, including their corners. -/
theorem charted_superlevel_faces {S : Set E3} {p : E3} {R t : ℝ} {u : E3 → ℝ}
    (hs : embedded_surface S) (hp : p ∉ S)
    (ho : regular_radius S p R) (hu : ∀ x ∈ S ∩ closedBall p R, ContDiffAt ℝ 1 u x)
    (ht : regular_height S p R u t) :
    ∃ C : ChartedSpace H₂ (superlevel S p R u t), ∀ b ∈ C.atlas,
      ∀ w ∈ b.source, (b w).val 0 = 0 ↔ u w.val = t ∨ dist w.val p = R := by
  let T := superlevel S p R u t
  let g := fun y => R - dist y p
  let h := fun y => u y - t
  suffices hh : ∀ x : T, ∃ b : OpenPartialHomeomorph T H₂, x ∈ b.source ∧
      ∀ w ∈ b.source, (b w).val 0 = 0 ↔ g w.val = 0 ∨ h w.val = 0 by
    choose b hb hface using hh
    refine ⟨⟨range b, b, hb, fun x => mem_range_self x⟩, ?_⟩
    rintro _ ⟨x, rfl⟩ w hw
    rw [hface x w hw]
    exact (or_congr (sub_eq_zero.trans eq_comm) sub_eq_zero).trans or_comm
  intro x
  obtain ⟨f, L, M, P, hf, hL, heq, hg, hh, hM, hP, hMP⟩ :=
    superlevel_transversality hs hp ho hu ht x.val x.property.1
  have hd (y) : y ∈ T ↔ y ∈ S ∧ 0 ≤ g y ∧ 0 ≤ h y := by
    simp only [T, superlevel, g, h, mem_inter_iff, mem_closedBall, mem_ofPred_eq,
      sub_nonneg, and_assoc]
  obtain ⟨_, hxg, hxh⟩ := (hd _).mp x.property
  rcases hxg.eq_or_lt with h₁ | h₁
  · rcases hxh.eq_or_lt with h₂ | h₂
    · let J := (L.prod (M.prod P)).toLinearMap
      have hsur : Function.Surjective J := hMP h₁.symm h₂.symm
      have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := J)
        (by simp [E3, finrank_prod])).mpr hsur
      let A := (LinearEquiv.ofBijective J ⟨hi, hsur⟩).toContinuousLinearEquiv
      have he : HasStrictFDerivAt (fun y => (f y, g y, h y)) (A : E3 →L[ℝ] Coord) x.val :=
        hf.prodMk (hg.prodMk hh)
      apply chart_with_faces (B := fun y => g y = 0 ∨ h y = 0) he
      filter_upwards [heq] with y hy
      exact ⟨(hd y).trans (and_congr_left' hy), Iff.rfl⟩
    · apply one_face_chart (B := fun y => g y = 0 ∨ h y = 0) (g := g) hf hg (hM h₁.symm)
      filter_upwards [heq, hh.continuousAt.eventually (lt_mem_nhds h₂)] with y hy hy'
      have hpos : 0 < h y := hy'
      simp only [hd, hy, hpos.le, hpos.ne', and_true, or_false, iff_self, and_self]
  have hn := hg.continuousAt.eventually (lt_mem_nhds h₁)
  rcases hxh.eq_or_lt with h₂ | h₂
  · apply one_face_chart (B := fun y => g y = 0 ∨ h y = 0) (g := h) hf hh (hP h₂.symm)
    filter_upwards [heq, hn] with y hy hy'
    have hpos : 0 < g y := hy'
    simp only [hd, hy, hpos.le, hpos.ne', true_and, false_or, iff_self, and_self]
  have hsur : Function.Surjective L :=
    LinearMap.surjective (f := L.toLinearMap) (fun h => hL (ContinuousLinearMap.coe_injective h))
  obtain ⟨Q, hQ⟩ := complete_differential (B := ℝ × ℝ) hsur (by simp [E3, finrank_prod])
  let A := (LinearEquiv.ofBijective (L.prod Q).toLinearMap hQ).toContinuousLinearEquiv
  let c := ((1, 1) : ℝ × ℝ) - Q x.val
  have he : HasStrictFDerivAt (fun y => (f y, Q y + c)) (A : E3 →L[ℝ] Coord) x.val :=
    hf.prodMk (Q.hasStrictFDerivAt.add_const c)
  have hc : Continuous (fun y => Q y + c) := Q.continuous.add continuous_const
  have hpos : 0 < (Q x.val + c).1 ∧ 0 < (Q x.val + c).2 := by simp [c]
  apply chart_with_faces (B := fun y => g y = 0 ∨ h y = 0) he
  filter_upwards [heq, hn, hh.continuousAt.eventually (lt_mem_nhds h₂),
    hc.fst.continuousAt.eventually (lt_mem_nhds hpos.1),
    hc.snd.continuousAt.eventually (lt_mem_nhds hpos.2)] with y hy ha hb hc' hd'
  have ha' : 0 < g y := ha
  have hb' : 0 < h y := hb
  have hu' : 0 < (Q y + c).1 := hc'
  have hv' : 0 < (Q y + c).2 := hd'
  simp only [hd, hy, ha'.le, hb'.le, hu'.le, hv'.le, ha'.ne', hb'.ne', hu'.ne', hv'.ne',
    and_true, iff_self, and_self]

end RemovableSingularityLean.FiniteGenus
