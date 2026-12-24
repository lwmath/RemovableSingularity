/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinSurfaceLocal
public import RemovableSingularityLean.LocalGeometry.MinOpenCut

/-!
# The intrinsic cut locus as a subset of the surface

§2. The exceptional set is defined by the surface distance and
ambient paths alone. An arbitrary minimizing arc lifts to the graph
spray. A minimizing extension of that ray projects to an extension of
the original arc, agreeing at every time.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

open OneSidedCurvature
open scoped ENNReal

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Endpoints of arclength minimizing paths which have no longer
minimizing continuation on the surface. The definition uses no chart. -/
@[expose] def intrinsicCutLocus (S : Set Space) (p : Space) (R : ℝ) : Set Space :=
  {q | ∃ (T : ℝ) (γ : ℝ → Space), 0 < T ∧ T < R ∧ γ 0 = p ∧ γ T = q ∧
    MapsTo γ (Icc 0 T) S ∧ LipschitzOnWith 1 γ (Icc 0 T) ∧
    intrinsicEDist S p q = ENNReal.ofReal T ∧
    ¬ ∃ (L : ℝ) (η : ℝ → Space), T < L ∧ EqOn η γ (Icc 0 T) ∧
      MapsTo η (Icc 0 L) S ∧ LipschitzOnWith 1 η (Icc 0 L) ∧
      intrinsicEDist S p (η L) = ENNReal.ofReal L}

theorem IsMetricGraph.intrinsicCutLocus_subset {u : Plane → ℝ} {U K : Set Plane}
    {X : Plane → Space} {S : Set Space} {x : Plane} {R : ℝ} (h : IsMetricGraph u U X S)
    (hx : x ∈ U) (hk : IsCompact K) (hKU : K ⊆ U)
    (hi : ∀ q ∈ S, intrinsicEDist S (X x) q < ENNReal.ofReal R → q ∈ X '' K) :
    intrinsicCutLocus S (X x) R ⊆ X '' graphCutLocus u U X S x R := by
  rintro q ⟨T, γ, ht, hlt, h0, h1, hm, hl, he, hn⟩
  obtain ⟨r, hr, hr'⟩ := exists_between hlt
  have hb (w : Space) (hw : w ∈ S) (hd : intrinsicEDist S (γ 0) w ≤ ENNReal.ofReal r) :
      w ∈ X '' K := by
    rw [h0] at hd
    exact hi _ hw (hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (ht.trans hr).le).mpr hr'))
  obtain ⟨a, y, z, hz, hz'⟩ := lift_minimizing_path h hk hKU hb ht hr hm hl (by rwa [h0, h1])
  have ha := hz.2.2.2.1 0 (left_mem_Icc.mpr ht.le)
  have hy := hz.2.2.2.1 T (right_mem_Icc.mpr ht.le)
  have hax := hz' 0 (left_mem_Icc.mpr ht.le)
  have hyq := hz' T (right_mem_Icc.mpr ht.le)
  rw [hz.1] at ha
  rw [hz.2.1] at hy
  rw [hz.1, h0] at hax
  rw [hz.2.1, h1] at hyq
  have hxa := h.injOn ha hx hax
  subst a
  refine ⟨y, ⟨hy, T, z, ht, hlt, hz, by rwa [hyq], ?_⟩, hyq⟩
  rintro ⟨L, w, hL, hw, hray, heq⟩
  refine hn ⟨L, fun s => X (w s).1, hL, ?_, fun _ hs => h.2.2.2.1 (hray.2.2.2.1 _ hs),
    h.lipschitz_ray hray.2.2.1 hray.2.2.2.1 hray.2.2.2.2, heq⟩
  intro s hs
  exact (congrArg (fun v : Plane × Plane => X v.1) (hw hs)).trans (hz' s hs)

open MeasureTheory

/-- The nonextendible endpoints have zero normalized surface area.
The comparison scale depends only on the curvature ceiling. -/
theorem exists_intrinsic_cut_radius (C : ℝ) :
    ∃ δ > 0, ∀ {u : Plane → ℝ} {U K : Set Plane} {X : Plane → Space} {S : Set Space}
      {x : Plane} {R : ℝ}, IsMetricGraph u U X S → x ∈ U → IsCompact K → K ⊆ U →
      (∀ q ∈ S, intrinsicEDist S (X x) q < ENNReal.ofReal R → q ∈ X '' K) →
      0 < R → R ≤ δ →
      (∀ y ∈ U, intrinsicEDist S (X x) (X y) < ENNReal.ofReal R →
        graphGauss (fderiv ℝ u y) (fderiv ℝ (fderiv ℝ u) y) ≤ C) →
      surfaceMeasure Space (intrinsicCutLocus S (X x) R) = 0 := by
  obtain ⟨δ, hδ, hcut⟩ := exists_open_graph_cut_radius C
  refine ⟨δ, hδ, ?_⟩
  intro u U K X S x R h hx hk hKU hi hr hr' hC
  exact measure_mono_null ((h.intrinsicCutLocus_subset hx hk hKU hi).trans
    (image_mono subset_union_left)) (hcut h hx hk hKU hi hr hr' hC)

end RemovableSingularityLean.LocalGeometry
