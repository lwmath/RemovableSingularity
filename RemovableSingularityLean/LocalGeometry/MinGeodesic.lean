/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinPropagation
import RemovableSingularityLean.LocalGeometry.MinDistanceSubpath
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Minimizing geodesics on compact interior graph balls

§2. The conclusion uses the original intrinsic distance on the
surface, with no restriction on the lengths of competitors and no
comparison radius imposed on the whole segment. A zero distance uses
the stationary solution. At positive distance every arclength minimizer
in the chart solves the geodesic equation.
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

/-- The given path itself is the base component of a spray solution.
Short replacements identify it, so no regularity of the minimizer is
assumed beyond its arclength bound. -/
theorem IsMetricGraph.minimizer_is_geodesic (h : IsMetricGraph u U X S)
    (hd : Module.finrank ℝ E = 2) (hx : x ∈ U) (hk : IsCompact K) (hKU : K ⊆ U)
    (hi : GraphBallInside X S x R K) (ht : 0 < T) (hlt : T < R)
    (h0 : c 0 = x) (h1 : c T = y) (hm : MapsTo c (Icc 0 T) K)
    (hl : LipschitzOnWith 1 (X ∘ c) (Icc 0 T))
    (he : intrinsicEDist S (X x) (X y) = ENNReal.ofReal T) :
    ∃ z, IsUnitGraphRay u K x y T z ∧ ∀ t ∈ Icc 0 T, (z t).1 = c t := by
  obtain ⟨r, hr, htr, hreg⟩ := exists_subsegment_radius h hd hk hKU hlt
  have ha := isCompact_graphRayEnds h.1 h.2.1 hk hKU ht x
  have hc : LipschitzOnWith 1 c (Icc 0 T) :=
    LipschitzOnWith.of_dist_le_mul fun s hs t h' =>
      (h.2.2.2.2.1 _ (hKU (hm hs)) _ (hKU (hm h'))).trans (hl.dist_le_mul s hs t h')
  have hshort (t : ℝ) (ht' : t ∈ Ioc 0 T) (hs : t < r) :
      ∃ z, IsUnitGraphRay u K x (c t) t z := by
    have hex := h.subsegment_ray hd hk hKU hi h0 h1 hm hl he htr hreg
      le_rfl ht'.1 ht'.2 (by simpa only [sub_zero] using hs)
    rwa [sub_zero, h0] at hex
  have hz := exists_ray_along_path hd h.1 h.2.1 hx hKU ha hc.continuousOn ht hr h0 hshort
    (fun ht' hts hs hsmall hw =>
      h.advance_ray hd hk hKU hi h0 h1 hm hl he htr hreg ht' hts hs hsmall hw)
  rwa [h1] at hz

/-- An ambient endpoint in a relatively compact short ball is joined by
a minimizing geodesic. Every subinterval realizes its intrinsic distance.
The compact containment assumption is for the open ball. -/
theorem IsMetricGraph.exists_minimizing_geodesic (h : IsMetricGraph u U X S)
    (hd : Module.finrank ℝ E = 2) (hx : x ∈ U) (hk : IsCompact K) (hKU : K ⊆ U)
    (hi : ∀ q ∈ S, intrinsicEDist S (X x) q < ENNReal.ofReal R → q ∈ X '' K)
    {p : Space} (hp : p ∈ S) (ht : intrinsicEDist S (X x) p < ENNReal.ofReal R) :
    ∃ (T : ℝ) (z : ℝ → E × E), 0 ≤ T ∧ T < R ∧
      intrinsicEDist S (X x) p = ENNReal.ofReal T ∧
      (z 0).1 = x ∧ X (z T).1 = p ∧
      IsIntegralCurveOn z (fun _ => graphSpray u) (Icc 0 T) ∧
      (∀ s ∈ Icc 0 T, (z s).1 ∈ K) ∧
      (∀ s ∈ Icc 0 T, graphMetric (fderiv ℝ u (z s).1) (z s).2 (z s).2 =
        if T = 0 then 0 else 1) ∧
      LipschitzOnWith 1 (fun s => X (z s).1) (Icc 0 T) ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
        intrinsicEDist S (X (z a).1) (X (z b).1) = ENNReal.ofReal (b - a) := by
  obtain ⟨y, hy, rfl⟩ := hi p hp ht
  by_cases hne : y = x
  · subst y
    rw [intrinsicEDist_self hp] at ht
    refine ⟨0, fun _ => (x, 0), le_rfl, ENNReal.ofReal_pos.mp ht,
      by rw [intrinsicEDist_self hp, ENNReal.ofReal_zero], rfl, rfl, ?_,
      fun _ _ => hy, ?_, ?_, ?_⟩
    · intro s _
      exact (hasDerivAt_const s (x, (0 : E))).hasDerivWithinAt.congr_deriv
        (by simp [graphSpray]; rfl)
    · simp [graphMetric]
    · exact (LipschitzWith.const (X x)).weaken zero_le_one |>.lipschitzOnWith
    · intro a b ha hab hb
      rw [intrinsicEDist_self hp, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (hb.trans ha))]
  obtain ⟨ht₀, hlt, he⟩ := h.distance_pos_lt hx (hKU hy) hne ht
  let T := chartDistance S (X x) X y
  obtain ⟨r, htr, hr⟩ := exists_between hlt
  have hi' : GraphBallInside X S x r K := fun q hq h' => hi q hq (h'.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (ht₀.trans htr).le).mpr hr))
  obtain ⟨c, h0, h1, hm, _, hl⟩ := h.min_competitor hk hKU hi' hx (hKU hy) ht₀.le htr he
  obtain ⟨z, hz, _⟩ := h.minimizer_is_geodesic hd hx hk hKU hi' ht₀ htr h0 h1 hm hl he
  have hlip := h.lipschitz_ray hz.2.2.1 (fun s hs => hKU (hz.2.2.2.1 s hs)) hz.2.2.2.2
  refine ⟨T, z, ht₀.le, hlt, he, hz.1, congrArg X hz.2.1, hz.2.2.1, hz.2.2.2.1,
    fun s hs => ?_, hlip, ?_⟩
  · rw [ite_eq_right ht₀.ne']
    exact hz.2.2.2.2 s hs
  · exact fun _ _ ha hab hb => intrinsicEDist_subpath (c := fun t => (z t).1)
      h hKU hz.1 hz.2.1 (fun _ hs => hz.2.2.2.1 _ hs) hlip he ha hab hb

end RemovableSingularityLean.LocalGeometry
