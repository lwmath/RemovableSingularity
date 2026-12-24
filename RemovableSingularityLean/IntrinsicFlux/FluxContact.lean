/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassDistances
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Contact with the reciprocal curvature radius

§5. Minimize the distance plus the reciprocal curvature
scale on the compact window. When the cap is active the center itself
works. Otherwise the intrinsic Lipschitz bound forces equality with
the reciprocal scale at a minimizer.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal

theorem flux_contact {S K : Set E3} {d : ℝ} {x : E3} (hs : embedded_surface S)
    (hK : IsCompact K) (hKS : K ⊆ S) (hd : 0 < d) (hx : x ∈ S)
    (hm : ∀ z ∈ S, intrinsicEDist S x z < E d → z ∈ K) :
    ∃ z ∈ K, (cappedRadius S d z = d ∨ cappedRadius S d z * (1 + gapBaseCurvature S z) = 1) ∧
      intrinsicEDist S x z + E (cappedRadius S d z) = E (cappedRadius S d x) := by
  let r := cappedRadius S d
  let F := fun z => intrinsicEDist S x z + E (1 / (1 + gapBaseCurvature S z))
  have hk (z : E3) : 1 ≤ 1 + gapBaseCurvature S z :=
    le_add_of_nonneg_right (RemovalCriteria.gapBaseCurvature_nonneg S z)
  have hpos (z) := zero_lt_one.trans_le (hk z)
  have hxK := hm x hx ((intrinsicEDist_self hx).trans_lt (ENNReal.ofReal_pos.mpr hd))
  have hF : ContinuousOn F S := by
    have hu : ContinuousOn (fun z => 1 / (1 + gapBaseCurvature S z)) S :=
      continuousOn_const.div (continuousOn_const.add
        (RemovalCriteria.continuousOn_gapBaseCurvature hs)) (fun z _ => (hpos z).ne')
    exact (mass_distance_continuous hs x).add (ENNReal.continuous_ofReal.comp_continuousOn hu)
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn ⟨x,hxK⟩ (hF.mono hKS)
  have hlo : min (E d) (F z) ≤ E (r x) := by
    rw [show r = cappedRadius S d from rfl,ofReal_cappedRadius]
    refine le_min (min_le_left _ _) (le_iInf₂ fun w hw => ?_)
    rcases lt_or_ge (intrinsicEDist S x w) (E d) with h|h
    · exact (min_le_right _ _).trans (hmin (hm w hw h))
    exact (min_le_left _ _).trans (h.trans (le_add_of_nonneg_right bot_le))
  rcases le_or_gt (E d) (F z) with hcap|hfree
  · rw [min_eq_left hcap] at hlo
    have hr := cappedRadius_pos hs hd hx
    refine ⟨x,hxK,Or.inl ?_,by rw [intrinsicEDist_self hx,zero_add]⟩
    exact le_antisymm (cappedRadius_le_cap hd.le S x)
      ((ENNReal.ofReal_le_ofReal_iff hr.le).mp hlo)
  rw [min_eq_right hfree.le] at hlo
  have hr : 0 ≤ r z := (cappedRadius_pos hs hd (hKS hz)).le
  have hdist : E (r x) ≤ intrinsicEDist S x z + E (r z) := by
    rw [← tsub_le_iff_right,← ENNReal.ofReal_sub _ hr]
    refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
    simpa only [edist_dist,Real.dist_eq] using edist_cappedRadius_le S d x z
  have hf : intrinsicEDist S x z ≠ ⊤ :=
    ((show intrinsicEDist S x z ≤ F z from le_add_of_nonneg_right bot_le).trans_lt
      (hfree.trans ENNReal.ofReal_lt_top)).ne
  have hrec : 1 / (1 + gapBaseCurvature S z) ≤ r z :=
    (ENNReal.ofReal_le_ofReal_iff hr).mp (ENNReal.le_of_add_le_add_left hf (hlo.trans hdist))
  refine ⟨z,hz,Or.inr (le_antisymm ((le_div_iff₀ (hpos z)).mp
    (cappedRadius_le_reciprocal (hKS hz) d)) ((div_le_iff₀ (hpos z)).mp hrec)),le_antisymm ?_ hdist⟩
  exact (add_le_add_right (ENNReal.ofReal_le_ofReal (cappedRadius_le_reciprocal (hKS hz) d))
    (intrinsicEDist S x z)).trans hlo

end RemovableSingularityLean.IntrinsicFlux
