/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassPacking
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Continuity of the intrinsic distances used in the packing

§4. The triangle inequality controls the distance to a fixed center
even at points where that distance is infinite. The same small intrinsic
balls give continuity of the real-valued capped radius.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology
open scoped ENNReal

private theorem mass_intrinsic_small {S : Set E3} {x : E3} (hs : embedded_surface S)
    (hx : x ∈ S) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[S] x, intrinsicEDist S x y < ε := by
  obtain ⟨t, _, ht, hlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  exact (mass_intrinsic_near hs hx (ENNReal.ofReal_pos.mp ht)).mono fun _ hy => hy.trans hlt

/-- Distance to any fixed center is continuous on the surface, including
components that cannot be reached from the center. -/
theorem mass_distance_continuous {S : Set E3} (hs : embedded_surface S) (z : E3) :
    ContinuousOn (intrinsicEDist S z) S := by
  intro x hx
  refine ENNReal.tendsto_nhds_of_Icc fun ε hε => ?_
  filter_upwards [mass_intrinsic_small hs hx hε] with y hy
  refine ⟨tsub_le_iff_right.mpr ?_, ?_⟩
  · exact (intrinsicEDist_triangle S z y x).trans
      (add_le_add_right ((intrinsicEDist_comm S y x).trans_le hy.le) _)
  · exact (intrinsicEDist_triangle S z x y).trans (add_le_add_right hy.le _)

/-- The intrinsic Lipschitz bound gives continuity of the capped radius
in the relative Euclidean topology of the surface. -/
theorem mass_radius_continuous {S : Set E3} (hs : embedded_surface S) (d : ℝ) :
    ContinuousOn (cappedRadius S d) S := by
  intro x hx
  refine EMetric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [mass_intrinsic_small hs hx hε] with y hy
  rw [edist_comm]
  exact (edist_cappedRadius_le S d x y).trans_lt hy

end RemovableSingularityLean.OneSidedCurvature
