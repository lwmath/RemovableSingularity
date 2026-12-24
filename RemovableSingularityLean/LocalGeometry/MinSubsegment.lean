/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinExistence
public import RemovableSingularityLean.LocalGeometry.MinDistanceStep
public import RemovableSingularityLean.LocalGeometry.MinJoinMatch
public import RemovableSingularityLean.LocalGeometry.MinRegular
public import RemovableSingularityLean.LocalGeometry.GraphApproximation
import RemovableSingularityLean.LocalGeometry.MinDistanceSubpath
import Mathlib.Tactic.Linarith

/-!
# Replacing short pieces of a length minimizer

§2. On a compact chart region there is a positive common comparison
scale. The compact containment margin supplies room for short competitors
centered anywhere along the minimizing path. There is no assumption on
conjugacy over the full length.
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

variable {c : ℝ → E} {r : ℝ}

theorem exists_subsegment_radius (h : IsMetricGraph u U X S)
    (hd : Module.finrank ℝ E = 2) (hk : IsCompact K) (hKU : K ⊆ U) (hlt : T < R) :
    ∃ r > 0, T + r ≤ R ∧ ∀ p : E, HasRegularGraphRays u U K p r := by
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn
    ((continuousOn_graphGauss_fderiv h.1 h.2.1).mono hKU)
  obtain ⟨δ, hδ, hreg⟩ := exists_regular_graph_rays (E := E) C
  refine ⟨min δ (R - T), lt_min hδ (sub_pos.mpr hlt), ?_, fun _ =>
    hreg hd h.1 h.2.1 hKU (min_le_left _ _) (fun q hq => (le_abs_self _).trans ?_)⟩
  · linarith [min_le_right δ (R - T)]
  · simpa only [Real.norm_eq_abs] using hC q hq

theorem IsMetricGraph.subsegment_ray (h : IsMetricGraph u U X S)
    (hd : Module.finrank ℝ E = 2) (hk : IsCompact K) (hKU : K ⊆ U)
    (hi : GraphBallInside X S x R K) (h0 : c 0 = x) (h1 : c T = y)
    (hm : MapsTo c (Icc 0 T) K) (hl : LipschitzOnWith 1 (X ∘ c) (Icc 0 T))
    (he : intrinsicEDist S (X x) (X y) = ENNReal.ofReal T)
    (htr : T + r ≤ R) (hr : ∀ p, HasRegularGraphRays u U K p r)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) (hsmall : b - a < r) :
    ∃ z, IsUnitGraphRay u K (c a) (c b) (b - a) z := by
  have ht := sub_pos.mpr hab
  have heq := intrinsicEDist_subpath h hKU h0 h1 hm hl he ha hab.le hb
  have ha' : a ∈ Icc 0 T := ⟨ha, hab.le.trans hb⟩
  have hca := hKU (hm ha')
  have hcb := hKU (hm (show b ∈ Icc 0 T from ⟨ha.trans hab.le, hb⟩))
  have hne : c b ≠ c a := by
    intro e
    rw [e, intrinsicEDist_self (h.2.2.2.1 hca)] at heq
    exact (ENNReal.ofReal_pos.mpr ht).ne heq
  have hball := graphBallInside_of_subpath h hi hKU h0 hm hl ha' (ht.trans hsmall).le
    (by linarith)
  have hlt := heq.trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le |>.mpr hsmall)
  have hex := h.exists_minimizing_ray hd hca hk hKU hball (hr _) hcb hne hlt
  rwa [chartDistance, heq, ENNReal.toReal_ofReal ht.le] at hex

/-- Continue an already chosen ray along a further short piece, keeping its
initial direction. Only its last short tail is used to match velocities. -/
theorem IsMetricGraph.advance_ray (h : IsMetricGraph u U X S)
    (hd : Module.finrank ℝ E = 2) (hk : IsCompact K) (hKU : K ⊆ U)
    (hi : GraphBallInside X S x R K) (h0 : c 0 = x) (h1 : c T = y)
    (hm : MapsTo c (Icc 0 T) K) (hl : LipschitzOnWith 1 (X ∘ c) (Icc 0 T))
    (he : intrinsicEDist S (X x) (X y) = ENNReal.ofReal T)
    (htr : T + r ≤ R) (hr : ∀ p, HasRegularGraphRays u U K p r)
    {t s : ℝ} {z : ℝ → E × E}
    (ht : 0 < t) (hts : t < s) (hs : s ≤ T) (hsmall : s - t < r)
    (hz : IsUnitGraphRay u K x (c t) t z) :
    ∃ w, IsUnitGraphRay u K x (c s) s w ∧ (w 0).2 = (z 0).2 := by
  obtain ⟨w, hw⟩ := h.subsegment_ray hd hk hKU hi h0 h1 hm hl he htr hr ht.le hts hs hsmall
  have hr0 := (sub_pos.mpr hts).trans hsmall
  obtain ⟨a, ha, ham⟩ := exists_between (lt_min ht hr0)
  have ha' : a ∈ Icc 0 t := ⟨ha.le, (lt_min_iff.mp ham).1.le⟩
  obtain ⟨v, hv, hev⟩ := tail_unit_ray hz ha'
  have hdist := intrinsicEDist_after_ray h hKU h0 h1 hm hl he hz ht.le ha' hts.le hs
  have hvw := match_unit_rays h (hr _) (hr _) ⟨ha, (lt_min_iff.mp ham).2⟩
    ⟨sub_pos.mpr hts, hsmall⟩ hv hw hdist
  obtain ⟨Z, hZ, heq, _⟩ := stitch_unit_rays ht (sub_pos.mpr hts) hz hw (hev.symm.trans hvw)
  rw [add_sub_cancel] at hZ
  exact ⟨Z, hZ, congrArg Prod.snd (heq (left_mem_Icc.mpr ht.le))⟩

end RemovableSingularityLean.LocalGeometry
