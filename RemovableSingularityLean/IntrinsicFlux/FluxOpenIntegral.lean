/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxOpenPartition
import Mathlib.Algebra.Order.Interval.Set.Monoid
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Arclength integrals after cutting at the angular seam

§5. Each interval is translated to start at zero.
No point is counted twice and the one omitted point has measure zero.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem flux_open_integral {J : Set ℝ} {a : ℝ} {b c : ℕ → ℝ}
    (hd : ∀ n m, n ≠ m → Disjoint (Ioo (b n) (c n)) (Ioo (b m) (c m)))
    (hi : (⋃ n, Ioo (b n) (c n)) ⊆ J)
    (hj : J ⊆ insert a (⋃ n, Ioo (b n) (c n))) (w : ℝ → ℝ≥0∞) :
    (∫⁻ x in J, w x) = ∑' n, ∫⁻ u in Ioo 0 (c n - b n), w (u + b n) := by
  have he : J =ᵐ[volume] ⋃ n, Ioo (b n) (c n) := by
    refine ae_eq_set.mpr ⟨?_,by rw [sdiff_eq_empty.mpr hi,measure_empty]⟩
    refine measure_mono_null (t := {a}) ?_ (measure_singleton a)
    exact fun _ hx => (hj hx.1).resolve_right hx.2
  rw [Measure.restrict_congr_set he,lintegral_iUnion (fun _ => measurableSet_Ioo)
    (fun {i j} h => hd i j h)]
  refine tsum_congr fun n => ?_
  have h := (measurePreserving_add_right volume (b n)).setLIntegral_comp_emb
    (MeasurableEquiv.addRight (b n)).measurableEmbedding w (Ioo 0 (c n - b n))
  simpa only [image_add_const_Ioo,zero_add,sub_add_cancel] using h.symm

end RemovableSingularityLean.IntrinsicFlux
