/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.FiniteGenus.RegularCuts

/-!
# The boundary of a transverse cut is a topological curve

§3. The two sides of each transverse corner form one line
in suitable coordinates. In particular neither local connectedness nor
a component bound needs to be imposed on this boundary.
-/

public section

open Set Filter Topology Module

namespace RemovableSingularityLean.FiniteGenus

local notation "Coord" => ℝ × ℝ × ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} {x : D} {f g h : E → ℝ} {L M P : E →L[ℝ] ℝ}

/-- Transverse simultaneous level sets have one-dimensional charts. -/
theorem chart_on_curve (hd : finrank ℝ E = 3)
    (hf : HasStrictFDerivAt f L x.val) (hg : HasStrictFDerivAt g M x.val)
    (hr : Function.Surjective (L.prod M))
    (hD : ∀ᶠ y in 𝓝 x.val, y ∈ D ↔ f y = 0 ∧ g y = 0) :
    ∃ b : OpenPartialHomeomorph D ℝ, x ∈ b.source := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨Q, hQ⟩ := complete_differential (B := ℝ) hr (by simp [hd, finrank_prod])
  let A := (LinearEquiv.ofBijective ((L.prod M).prod Q).toLinearMap hQ).toContinuousLinearEquiv
  let i := ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ
  have he : HasStrictFDerivAt (fun y => (f y, g y, Q y))
      (A.trans i : E →L[ℝ] Coord) x.val :=
    i.toContinuousLinearMap.hasStrictFDerivAt.comp x.val
      ((hf.prodMk hg).prodMk Q.hasStrictFDerivAt)
  let a : ℝ → Coord := fun s => (0, 0, s)
  have ha : IsEmbedding a := IsEmbedding.of_leftInverse
    (f := fun z : Coord => z.2.2) (fun _ => rfl) (by fun_prop) (by unfold a; fun_prop)
  apply chart_of_embedded_model ha he.mem_toOpenPartialHomeomorph_source
  filter_upwards [hD] with y hy
  rw [hy]
  change f y = 0 ∧ g y = 0 ↔ (f y, g y, Q y) ∈ range a
  constructor
  · rintro ⟨hu, hv⟩
    exact ⟨Q y, by rw [hu, hv]⟩
  · rintro ⟨w, hw⟩
    exact ⟨(congrArg Prod.fst hw).symm, (congrArg (fun z : Coord => z.2.1) hw).symm⟩

/-- The oriented axes making up a corner are parametrized by the
difference of the two active coordinates. -/
private theorem axes_model :
    ∃ a : ℝ → Coord, IsEmbedding a ∧ ∀ z, z ∈ range a ↔ z.1 = 0 ∧
      ((z.2.1 = 0 ∧ 0 ≤ z.2.2) ∨ (z.2.2 = 0 ∧ 0 ≤ z.2.1)) := by
  let a : ℝ → Coord := fun s => (0, max s 0, max (-s) 0)
  let b : Coord → ℝ := fun z => z.2.1 - z.2.2
  have h : Function.LeftInverse b a := by
    intro s
    rcases le_total 0 s with hs | hs
    · simp [b, a, max_eq_left hs, max_eq_right (neg_nonpos.mpr hs)]
    · simp [b, a, max_eq_right hs, max_eq_left (neg_nonneg.mpr hs)]
  refine ⟨a, IsEmbedding.of_leftInverse h (by unfold b; fun_prop) (by unfold a; fun_prop), ?_⟩
  intro z
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨rfl, ?_⟩
    rcases le_total 0 s with hs | hs
    · exact .inr ⟨max_eq_right (neg_nonpos.mpr hs), le_max_right _ _⟩
    · exact .inl ⟨max_eq_right hs, le_max_right _ _⟩
  · rcases z with ⟨u, v, w⟩
    change u = 0 ∧ (v = 0 ∧ 0 ≤ w ∨ w = 0 ∧ 0 ≤ v) → _
    rintro ⟨rfl, ⟨rfl, hw⟩ | ⟨rfl, hv⟩⟩
    · exact ⟨-w, by simp [a, max_eq_right (neg_nonpos.mpr hw), max_eq_left hw]⟩
    · exact ⟨v, by simp [a, max_eq_left hv, max_eq_right (neg_nonpos.mpr hv)]⟩

/-- The boundary still has line charts at the corners of the cut. -/
theorem chart_on_corner_outline (hd : finrank ℝ E = 3)
    (hf : HasStrictFDerivAt f L x.val) (hg : HasStrictFDerivAt g M x.val)
    (hh : HasStrictFDerivAt h P x.val) (hr : Function.Surjective (L.prod (M.prod P)))
    (hD : ∀ᶠ y in 𝓝 x.val, y ∈ D ↔ f y = 0 ∧
      ((g y = 0 ∧ 0 ≤ h y) ∨ (h y = 0 ∧ 0 ≤ g y))) :
    ∃ b : OpenPartialHomeomorph D ℝ, x ∈ b.source := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let T := (L.prod (M.prod P)).toLinearMap
  have hdim : finrank ℝ E = finrank ℝ Coord := by simp [hd, finrank_prod]
  have hb : Function.Bijective T :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T) hdim).mpr hr, hr⟩
  let A := (LinearEquiv.ofBijective T hb).toContinuousLinearEquiv
  have he : HasStrictFDerivAt (fun y => (f y, g y, h y)) (A : E →L[ℝ] Coord) x.val :=
    hf.prodMk (hg.prodMk hh)
  obtain ⟨a, ha, him⟩ := axes_model
  apply chart_of_embedded_model ha he.mem_toOpenPartialHomeomorph_source
  exact hD.mono fun y hy => hy.trans (him (f y, g y, h y)).symm

/-- Positive coordinates impose no local restriction. Thus each
point of the boundary has either a regular curve or a corner chart. -/
theorem charted_cut_outline (hd : finrank ℝ E = 3)
    {S : Set E} (hD : D = {y ∈ S | (g y = 0 ∧ 0 ≤ h y) ∨ (h y = 0 ∧ 0 ≤ g y)})
    (hreg : ∀ x ∈ D, ∃ (f : E → ℝ) (L M P : E →L[ℝ] ℝ),
      HasStrictFDerivAt f L x ∧ (∀ᶠ y in 𝓝 x, y ∈ S ↔ f y = 0) ∧
      HasStrictFDerivAt g M x ∧ HasStrictFDerivAt h P x ∧
      (g x = 0 → Function.Surjective (L.prod M)) ∧
      (h x = 0 → Function.Surjective (L.prod P)) ∧
      (g x = 0 → h x = 0 → Function.Surjective (L.prod (M.prod P)))) :
    Nonempty (ChartedSpace ℝ D) := by
  apply charted_space_of_cut_charts
  intro x
  obtain ⟨f, L, M, P, hf, heq, hg, hh, hM, hP, hMP⟩ := hreg _ x.property
  have hd' (y) : y ∈ D ↔ y ∈ S ∧ (g y = 0 ∧ 0 ≤ h y ∨ h y = 0 ∧ 0 ≤ g y) := by
    rw [hD]; rfl
  have corner (hm : g x.val = 0) (hn : h x.val = 0) :
      ∃ b : OpenPartialHomeomorph D ℝ, x ∈ b.source := by
    apply chart_on_corner_outline hd hf hg hh (hMP hm hn)
    filter_upwards [heq] with y hy
    rw [hd', hy]
  rcases ((hd' _).mp x.property).2 with ⟨hm, hn⟩ | ⟨hn, hm⟩
  · rcases hn.eq_or_lt with h₁ | h₁
    · exact corner hm h₁.symm
    apply chart_on_curve hd hf hg (hM hm)
    filter_upwards [heq, hh.continuousAt.eventually (lt_mem_nhds h₁)] with y hy hp
    have hpos : 0 < h y := hp
    simp only [hd', hy, hpos.le, hpos.ne', and_true, false_and, or_false]
  · rcases hm.eq_or_lt with h₁ | h₁
    · exact corner h₁.symm hn
    apply chart_on_curve hd hf hh (hP hn)
    filter_upwards [heq, hg.continuousAt.eventually (lt_mem_nhds h₁)] with y hy hp
    have hpos : 0 < g y := hp
    simp only [hd', hy, hpos.le, hpos.ne', and_true, false_and, false_or]

end RemovableSingularityLean.FiniteGenus
