/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinBranch
public import RemovableSingularityLean.LocalGeometry.MinGraph
import RemovableSingularityLean.LocalGeometry.MinContain
import RemovableSingularityLean.LocalGeometry.MinDistanceSubpath
import RemovableSingularityLean.LocalGeometry.MinSeedSpeed
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Continuing a minimizing path after a unit ray

§2. Suppose a unit ray from the center joins a minimizing path at
the same time. Its final segment, followed by any subsequent portion of
the path, still realizes the intrinsic distance between its endpoints.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set OneSidedCurvature

local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} {U K : Set E} {X : E → Space} {S : Set Space}
    {x y : E} {c : ℝ → E} {T : ℝ}

/-- The final segment of a unit ray, started at time zero, is a unit ray
with the same terminal velocity. -/
theorem tail_unit_ray {t a : ℝ} {z : ℝ → E × E}
    (hz : IsUnitGraphRay u K x y t z) (ha : a ∈ Icc 0 t) :
    ∃ w, IsUnitGraphRay u K (z (t - a)).1 y a w ∧ (w a).2 = (z t).2 := by
  have hf : MapsTo (fun s => t - a + s) (Icc 0 a) (Icc 0 t) := by
    intro s hs
    refine ⟨add_nonneg (sub_nonneg.mpr ha.2) hs.1, ?_⟩
    exact (add_le_add_right hs.2 (t - a)).trans_eq (sub_add_cancel t a)
  have hd (s : ℝ) (_ : s ∈ Icc 0 a) :
      HasDerivWithinAt (fun r => t - a + r) 1 (Icc 0 a) s :=
    ((hasDerivAt_id' s).const_add (t - a)).hasDerivWithinAt
  refine ⟨fun s => z (t - a + s), ⟨?_, ?_, ?_,
    fun _ hs => hz.2.2.2.1 _ (hf hs), fun _ hs => hz.2.2.2.2 _ (hf hs)⟩, ?_⟩
  · simp only [add_zero]
  · simp only [sub_add_cancel, hz.2.1]
  · simpa only [one_smul] using graphSpray_affine hz.2.2.1 hf hd
  · simp only [sub_add_cancel]

/-- A terminal piece of a unit ray arriving at `c t` and the part of `c` from
`t` to `s` together have length equal to the intrinsic endpoint distance. -/
theorem intrinsicEDist_after_ray (h : IsMetricGraph u U X S) (hKU : K ⊆ U)
    (h0 : c 0 = x) (h1 : c T = y) (hm : MapsTo c (Icc 0 T) K)
    (hl : LipschitzOnWith 1 (X ∘ c) (Icc 0 T))
    (hd : intrinsicEDist S (X x) (X y) = ENNReal.ofReal T)
    {t a s : ℝ} {z : ℝ → E × E} (hz : IsUnitGraphRay u K x (c t) t z)
    (ht : 0 ≤ t) (ha : a ∈ Icc 0 t) (hs : t ≤ s) (hsT : s ≤ T) :
    intrinsicEDist S (X (z (t - a)).1) (X (c s)) = ENNReal.ofReal (a + (s - t)) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw, _⟩ := tail_unit_ray hz ha
    have htail := h.intrinsic_le_time hw.2.2.1 (fun r hr => hKU (hw.2.2.2.1 r hr))
      hw.2.2.2.2 (right_mem_Icc.mpr ha.1)
    rw [hw.1, hw.2.1] at htail
    have hsub := intrinsicEDist_subpath h hKU h0 h1 hm hl hd ht hs hsT
    rw [ENNReal.ofReal_add ha.1 (sub_nonneg.mpr hs)]
    exact (intrinsicEDist_triangle S _ (X (c t)) _).trans (add_le_add htail hsub.le)
  · have hpre := h.intrinsic_le_time hz.2.2.1 (fun r hr => hKU (hz.2.2.2.1 r hr))
      hz.2.2.2.2 (show t - a ∈ Icc 0 t from ⟨sub_nonneg.mpr ha.2, sub_le_self _ ha.1⟩)
    rw [hz.1] at hpre
    have hxs := intrinsicEDist_subpath h hKU h0 h1 hm hl hd le_rfl (ht.trans hs) hsT
    rw [h0, sub_zero] at hxs
    apply (ENNReal.add_le_add_iff_left (a := ENNReal.ofReal (t - a)) ENNReal.ofReal_ne_top).mp
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ha.2) (add_nonneg ha.1 (sub_nonneg.mpr hs)),
      ← add_assoc, sub_add_cancel, add_sub_cancel, ← hxs]
    exact (intrinsicEDist_triangle S _ (X (z (t - a)).1) _).trans (add_le_add_left hpre _)

end RemovableSingularityLean.LocalGeometry
