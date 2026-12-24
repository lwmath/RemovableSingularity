/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinReach
public import RemovableSingularityLean.LocalGeometry.MinRadial
public import RemovableSingularityLean.LocalGeometry.MinBranch
public import RemovableSingularityLean.LocalGeometry.MinContain
public import RemovableSingularityLean.LocalGeometry.MinSeed
import Mathlib.Tactic.Linarith

/-!
# Attainment by a geodesic before conjugacy

§2. Compare with any arclength competitor. Propagate a ray of at
most the allowed length, using a local inverse away from the center and
the small-velocity inverse at the center. Compactness closes the argument
even when the active branch changes.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open OneSidedCurvature
open scoped ENNReal NNReal

local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {u : E → ℝ} {U K : Set E} {X : E → Space} {S : Set Space}
  {x y : E} {R T : ℝ}

/-- Include the constant path at the center without requiring a choice
of unit tangent vector there. -/
@[expose] def graphRayLengths (u : E → ℝ) (K : Set E) (x : E) (R : ℝ) : Set (ℝ × E) :=
  insert (0, x) ((fun p => (p.1, p.2.2)) '' graphRayEnds u K x R)

theorem isCompact_graphRayLengths (ha : IsCompact (graphRayEnds u K x R)) :
    IsCompact (graphRayLengths u K x R) :=
  (ha.image (continuous_fst.prodMk continuous_snd.snd)).insert _

theorem mem_graphRayLengths_iff :
    (T, y) ∈ graphRayLengths u K x R ↔
      (T = 0 ∧ y = x) ∨ (T ∈ Icc 0 R ∧ ∃ z, IsUnitGraphRay u K x y T z) := by
  constructor
  · rintro (he | ⟨⟨t, v, w⟩, ⟨ht, z, h0, _, he, hz, hm, hv⟩, e⟩)
    · exact .inl (Prod.mk.inj he)
    · cases e
      exact .inr ⟨ht, z, h0, he, hz, hm, hv⟩
  · rintro (⟨rfl, rfl⟩ | ⟨ht, z, h0, he, hz, hm, hv⟩)
    · exact .inl rfl
    · exact .inr ⟨(T, (z 0).2, y), ⟨ht, z, h0, rfl, he, hz, hm, hv⟩, rfl⟩

theorem IsMetricGraph.mem_lengths (h : IsMetricGraph u U X S)
    (hKU : K ⊆ U) (hi : GraphBallInside X S x R K) (hT : T ∈ Icc 0 R)
    {z : ℝ → E × E} (hz : IsUnitGraphRay u U x y T z) :
    (T, y) ∈ graphRayLengths u K x R := by
  obtain ⟨h0, he, hsol, hm, hv⟩ := hz
  exact .inr ⟨_, h.mem_rayEnds hKU hi hT h0 hsol hm hv, Prod.ext rfl he⟩

theorem IsMetricGraph.rayBudget_of_competitor (h : IsMetricGraph u U X S)
    (hd : Module.finrank ℝ E = 2) (hx : x ∈ U) (hKU : K ⊆ U)
    (hi : GraphBallInside X S x R K) (ha : IsCompact (graphRayEnds u K x R))
    (hr : HasRegularGraphRays u U K x R)
    {L : ℝ} {c : ℝ → E} (hL : 0 ≤ L) (hl : L < R)
    (h0 : c 0 = x) (hm : MapsTo c (Icc 0 L) K)
    (hc : LipschitzOnWith 1 c (Icc 0 L)) (hc' : LipschitzOnWith 1 (X ∘ c) (Icc 0 L)) :
    (L, c L) ∈ rayBudget (graphRayLengths u K x R) R := by
  refine mem_rayBudget_of_path (isCompact_graphRayLengths ha) hL hl hc.continuousOn
    (mem_graphRayLengths_iff.mpr (.inl ⟨rfl, h0⟩)) ?_
  intro t ht T htr hmem ε hε
  have ht' := Ico_subset_Icc_self ht
  have hct : Tendsto c (𝓝[>] t) (𝓝 (c t)) :=
    (hc.continuousOn t ht').tendsto.mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT ht.2)
        (fun _ hs => ⟨ht.1.trans hs.1.le, hs.2.le⟩)))
  rw [mem_graphRayLengths_iff] at hmem
  by_cases hT : T = 0
  · subst T
    have htx : c t = x := by
      rcases hmem with h' | ⟨_, z, hz0, he, _⟩
      · exact h'.2
      · exact he.symm.trans hz0
    rw [htx] at hct
    have hseed := exists_short_unit_ray hd h.1 h.2.1 hx
      (lt_min hε (hL.trans_lt hl))
    filter_upwards [hct.eventually hseed, self_mem_nhdsWithin] with s hst (hts : t < s)
    intro _
    have hb : 0 ≤ (1 + ε) * (s - t) := mul_nonneg (by linarith) (sub_nonneg.mpr hts.le)
    by_cases he : c s = x
    · exact ⟨0, by simp; linarith, mem_graphRayLengths_iff.mpr (.inl ⟨rfl, he⟩)⟩
    obtain ⟨D, z, hD, hl', hz⟩ := hst he
    obtain ⟨hde, hdr⟩ := lt_min_iff.mp hl'
    exact ⟨D, by simp; linarith, h.mem_lengths hKU hi ⟨hD.le, hdr.le⟩ (z := z) hz⟩
  obtain ⟨hT', z, hz⟩ := hmem.resolve_left (fun h' => hT h'.1)
  obtain ⟨r, v, he, hd', _, hg, hb, _⟩ := hr (lt_of_le_of_ne hT'.1 (Ne.symm hT)) htr hz
  have hv := hz.2.2.2.2 T (right_mem_Icc.mpr hT'.1)
  rw [hz.2.1] at hv
  have hbound := h.radial_along_path ht (hKU (hm ht')) hc hc' hv
    (hd'.differentiableAt (by decide)) hg hε
  have hn := hd'.continuousAt.eventually (Iio_mem_nhds (show r (c t) < R by rwa [he]))
  filter_upwards [hbound, hct.eventually hb, hct.eventually hn] with s hs hq hsr
  intro _
  obtain ⟨hp, w, hw, _⟩ := hq
  refine ⟨r (c s), ?_, h.mem_lengths hKU hi ⟨hp.le, le_of_lt hsr⟩ hw⟩
  simpa only [he, ite_eq_right hT, mul_zero, add_zero] using hs

end RemovableSingularityLean.LocalGeometry
