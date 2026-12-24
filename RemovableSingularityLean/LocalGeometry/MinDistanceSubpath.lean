/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinGraph

/-!
# Subsegments and moving centers in one graph chart

§2. On a minimizing path parametrized by arclength the intrinsic
distance between any two points equals the elapsed time. An initial
segment of duration `a` leaves room for a closed ball of radius `R - a`
about its endpoint in the original chart.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set OneSidedCurvature

local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E → ℝ} {U K : Set E} {X : E → Space} {S : Set Space}
    {x y : E} {c : ℝ → E} {T R : ℝ}

theorem intrinsicEDist_interval_le {γ : ℝ → Space}
    (hm : MapsTo γ (Icc 0 T) S) (hl : LipschitzOnWith 1 γ (Icc 0 T))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    intrinsicEDist S (γ a) (γ b) ≤ ENNReal.ofReal (b - a) := by
  have hshift : MapsTo (fun t => a + t) (Icc 0 (b - a)) (Icc 0 T) := by
    intro t ht
    refine ⟨add_nonneg ha ht.1, (add_le_add_right ht.2 a).trans ?_⟩
    rwa [add_sub_cancel]
  have hmap := hm.comp hshift
  have hlip := hl.comp (isometry_add_left a).lipschitzWith.lipschitzOnWith hshift
  simpa only [Function.comp_apply, add_zero, add_sub_cancel, one_mul, NNReal.coe_one] using
    intrinsicEDist_le_of_lipschitzOnWith (sub_nonneg.mpr hab) hmap hlip

/-- Each ordered subsegment realizes the intrinsic distance between its endpoints. -/
theorem intrinsicEDist_interval_eq {γ : ℝ → Space}
    (hm : MapsTo γ (Icc 0 T) S) (hl : LipschitzOnWith 1 γ (Icc 0 T))
    (hd : intrinsicEDist S (γ 0) (γ T) = ENNReal.ofReal T)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    intrinsicEDist S (γ a) (γ b) = ENNReal.ofReal (b - a) := by
  have hpre := intrinsicEDist_interval_le hm hl le_rfl ha (hab.trans hb)
  have hpost := intrinsicEDist_interval_le hm hl (ha.trans hab) hb le_rfl
  rw [sub_zero] at hpre
  refine le_antisymm (intrinsicEDist_interval_le hm hl ha hab hb) ?_
  apply (ENNReal.add_le_add_iff_left (a := ENNReal.ofReal a) ENNReal.ofReal_ne_top).mp
  apply (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (T - b)) ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_add ha (sub_nonneg.mpr hab), add_sub_cancel,
    ← ENNReal.ofReal_add (ha.trans hab) (sub_nonneg.mpr hb), add_sub_cancel, ← hd]
  refine (intrinsicEDist_triangle S (γ 0) (γ b) (γ T)).trans (add_le_add ?_ hpost)
  exact (intrinsicEDist_triangle S (γ 0) (γ a) (γ b)).trans (add_le_add_left hpre _)

/-- Each ordered subsegment realizes the intrinsic distance between its endpoints. -/
theorem intrinsicEDist_subpath (h : IsMetricGraph u U X S) (hKU : K ⊆ U)
    (h0 : c 0 = x) (h1 : c T = y) (hm : MapsTo c (Icc 0 T) K)
    (hl : LipschitzOnWith 1 (X ∘ c) (Icc 0 T))
    (hd : intrinsicEDist S (X x) (X y) = ENNReal.ofReal T)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    intrinsicEDist S (X (c a)) (X (c b)) = ENNReal.ofReal (b - a) := by
  subst x y
  exact intrinsicEDist_interval_eq (h.2.2.2.1.comp (hm.mono_right hKU)) hl hd ha hab hb

/-- Moving the center along a 1-Lipschitz path preserves containment for
every radius whose sum with the elapsed time is at most the initial radius. -/
theorem graphBallInside_of_subpath (h : IsMetricGraph u U X S)
    (hi : GraphBallInside X S x R K) (hKU : K ⊆ U) (h0 : c 0 = x)
    (hm : MapsTo c (Icc 0 T) K) (hl : LipschitzOnWith 1 (X ∘ c) (Icc 0 T))
    {a r : ℝ} (ha : a ∈ Icc 0 T) (hr : 0 ≤ r) (har : a + r ≤ R) :
    GraphBallInside X S (c a) r K := by
  intro z hz hd
  have hpre := intrinsicEDist_interval_le (h.2.2.2.1.comp (hm.mono_right hKU)) hl
    le_rfl ha.1 ha.2
  simp only [Function.comp_apply, h0, sub_zero] at hpre
  apply hi z hz
  refine (intrinsicEDist_triangle S (X x) (X (c a)) z).trans ((add_le_add hpre hd).trans ?_)
  rw [← ENNReal.ofReal_add ha.1 hr]
  exact ENNReal.ofReal_le_ofReal har

end RemovableSingularityLean.LocalGeometry
