/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.FiniteGenus.RegularCharts
public import RemovableSingularityLean.FiniteGenus.Subsurfaces
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Constructing compact-surface charts from transverse equations

Use the defining function of the Euclidean surface and the active
inequalities. At an interior point one differential is prescribed, at
a boundary point two, and at a corner all three. This gives the
half-space charts needed in §3.
-/

public section

open Set Filter Topology Module

namespace RemovableSingularityLean.FiniteGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Complete a surjective differential by linear coordinates on its kernel. -/
theorem complete_differential {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {L : E →L[ℝ] A} (h : Function.Surjective L)
    (hd : finrank ℝ E = finrank ℝ A + finrank ℝ B) :
    ∃ Q : E →L[ℝ] B, Function.Bijective (L.prod Q) := by
  let K := LinearMap.ker L.toLinearMap
  have he : finrank ℝ K = finrank ℝ B := by
    have hm := L.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr h, finrank_top, hd] at hm
    exact Nat.add_left_cancel hm
  let e := LinearEquiv.ofFinrankEq K B he
  obtain ⟨q, hq⟩ := e.toLinearMap.exists_extend
  let Q := q.toContinuousLinearMap
  have hinj : Function.Injective (L.prod Q) := by
    have hzero (v : E) (hv : (L.prod Q) v = 0) : v = 0 := by
      let w : K := ⟨v, show L v = 0 from congrArg Prod.fst hv⟩
      have hw : q v = e w := DFunLike.congr_fun hq w
      have hw' : e w = 0 := hw.symm.trans (congrArg Prod.snd hv)
      exact congrArg Subtype.val (e.injective (hw'.trans (map_zero e).symm))
    exact fun x y hxy => sub_eq_zero.mp (hzero (x - y) (by rw [map_sub, hxy, sub_self]))
  have hdim : finrank ℝ E = finrank ℝ (A × B) := hd.trans finrank_prod.symm
  exact ⟨Q, hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (L.prod Q).toLinearMap) hdim).mp hinj⟩

local notation "Coord" => ℝ × ℝ × ℝ
local notation "H₂" => EuclideanHalfSpace 2

variable {D : Set E} {x : D} {f g h : E → ℝ} {L M P : E →L[ℝ] ℝ}

/-- The two regular equations and any complementary linear coordinate
give local half-space coordinates. -/
theorem chart_at_boundary (hd : finrank ℝ E = 3)
    (hf : HasStrictFDerivAt f L x.val) (hg : HasStrictFDerivAt g M x.val)
    (hr : Function.Surjective (L.prod M))
    (hD : ∀ᶠ y in 𝓝 x.val, y ∈ D ↔ f y = 0 ∧ 0 ≤ g y) :
    ∃ b : OpenPartialHomeomorph D H₂, x ∈ b.source := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨Q, hQ⟩ := complete_differential (B := ℝ) hr (by simp [hd, finrank_prod])
  let A := (LinearEquiv.ofBijective ((L.prod M).prod Q).toLinearMap hQ).toContinuousLinearEquiv
  let i := ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ
  have he : HasStrictFDerivAt (fun y => (f y, g y, Q y))
      (A.trans i : E →L[ℝ] Coord) x.val :=
    i.toContinuousLinearMap.hasStrictFDerivAt.comp x.val
      ((hf.prodMk hg).prodMk Q.hasStrictFDerivAt)
  exact chart_of_regular_cut he hD

/-- At an interior point use the other two linear coordinates, translating
the first one so that the inequality is strict on a neighborhood. -/
theorem chart_at_interior (hd : finrank ℝ E = 3) (hf : HasStrictFDerivAt f L x.val)
    (hr : L ≠ 0) (hD : ∀ᶠ y in 𝓝 x.val, y ∈ D ↔ f y = 0) :
    ∃ b : OpenPartialHomeomorph D H₂, x ∈ b.source := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hs : Function.Surjective L := by
    obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
      by_contra hn
      exact hr (ContinuousLinearMap.ext fun v => Classical.byContradiction fun h => hn ⟨v, h⟩)
    exact fun r => ⟨(r / L v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  obtain ⟨Q, hQ⟩ := complete_differential (B := ℝ × ℝ) hs (by simp [hd, finrank_prod])
  let A := (LinearEquiv.ofBijective (L.prod Q).toLinearMap hQ).toContinuousLinearEquiv
  let c : ℝ × ℝ := (1, 0) - Q x.val
  have he : HasStrictFDerivAt (fun y => (f y, Q y + c)) (A : E →L[ℝ] Coord) x.val :=
    hf.prodMk (Q.hasStrictFDerivAt.add_const c)
  have hc : Continuous (fun y => (Q y + c).1) := by fun_prop
  have hp : 0 < (Q x.val + c).1 := by simp [c]
  apply chart_of_regular_cut he
  filter_upwards [hD, hc.continuousAt.eventually (lt_mem_nhds hp)] with y hy hy'
  exact hy.trans (and_iff_left (le_of_lt hy')).symm

/-- If the two level curves on the surface cross transversely, the
three differentials form a coordinate system in the ambient space. -/
theorem chart_at_corner (hd : finrank ℝ E = 3)
    (hf : HasStrictFDerivAt f L x.val) (hg : HasStrictFDerivAt g M x.val)
    (hh : HasStrictFDerivAt h P x.val) (hr : Function.Surjective (L.prod (M.prod P)))
    (hD : ∀ᶠ y in 𝓝 x.val, y ∈ D ↔ f y = 0 ∧ 0 ≤ g y ∧ 0 ≤ h y) :
    ∃ b : OpenPartialHomeomorph D H₂, x ∈ b.source := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let T := (L.prod (M.prod P)).toLinearMap
  have hdim : finrank ℝ E = finrank ℝ Coord := by simp [hd, finrank_prod]
  have hb : Function.Bijective T :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T) hdim).mpr hr, hr⟩
  let A := (LinearEquiv.ofBijective T hb).toContinuousLinearEquiv
  have he : HasStrictFDerivAt (fun y => (f y, g y, h y)) (A : E →L[ℝ] Coord) x.val :=
    hf.prodMk (hg.prodMk hh)
  exact chart_of_regular_corner he hD

/-- For a cut by two inequalities, independence is required only for
the active constraints. This includes the case of two disjoint boundary
levels in a compact annulus. -/
theorem charted_regular_double_cut (hd : finrank ℝ E = 3)
    {S : Set E} (hD : D = {y ∈ S | 0 ≤ g y ∧ 0 ≤ h y})
    (hreg : ∀ x ∈ D, ∃ (f : E → ℝ) (L M P : E →L[ℝ] ℝ),
      HasStrictFDerivAt f L x ∧ L ≠ 0 ∧ (∀ᶠ y in 𝓝 x, y ∈ S ↔ f y = 0) ∧
      HasStrictFDerivAt g M x ∧ HasStrictFDerivAt h P x ∧
      (g x = 0 → Function.Surjective (L.prod M)) ∧
      (h x = 0 → Function.Surjective (L.prod P)) ∧
      (g x = 0 → h x = 0 → Function.Surjective (L.prod (M.prod P)))) :
    Nonempty (ChartedSpace H₂ D) := by
  apply charted_space_of_cut_charts
  intro x
  obtain ⟨f, L, M, P, hf, hL, heq, hg, hh, hM, hP, hMP⟩ := hreg _ x.property
  have hd' (y) : y ∈ D ↔ y ∈ S ∧ 0 ≤ g y ∧ 0 ≤ h y := by rw [hD]; rfl
  obtain ⟨_, hxg, hxh⟩ := (hd' _).mp x.property
  rcases hxg.eq_or_lt with h₁ | h₁
  · rcases hxh.eq_or_lt with h₂ | h₂
    · apply chart_at_corner hd hf hg hh (hMP h₁.symm h₂.symm)
      filter_upwards [heq] with y hy
      rw [hd', hy]
    · apply chart_at_boundary hd hf hg (hM h₁.symm)
      filter_upwards [heq, hh.continuousAt.eventually (lt_mem_nhds h₂)] with y hy hp
      rw [hd', hy, and_iff_left (le_of_lt hp)]
  · have hn := hg.continuousAt.eventually (lt_mem_nhds h₁)
    rcases hxh.eq_or_lt with h₂ | h₂
    · apply chart_at_boundary hd hf hh (hP h₂.symm)
      filter_upwards [heq, hn] with y hy hp
      rw [hd', hy, and_iff_right (le_of_lt hp)]
    · apply chart_at_interior hd hf hL
      filter_upwards [heq, hn, hh.continuousAt.eventually (lt_mem_nhds h₂)] with y hy hp hq
      rw [hd', hy, and_iff_left (show 0 ≤ g y ∧ 0 ≤ h y from ⟨le_of_lt hp, le_of_lt hq⟩)]

end RemovableSingularityLean.FiniteGenus
