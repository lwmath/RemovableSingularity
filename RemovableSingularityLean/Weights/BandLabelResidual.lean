/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabelMass
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A uniform residual bound does not grow with the number of hits
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

variable {F : E3 → E3 → ℝ} {ν : E3} {e A : Fin 2 → E3} {W : E3 → ℝ}
  {k : ℝ → ℝ} {θ J L : ℝ}

theorem band_label_residual (hf : bandFrame S M δ i x p n s a)
    (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hk : Continuous k) (hi : Integrable k) (hs : Function.support k ⊆ Iic L)
    (hone : ∫ v, k v = 1) (hθ : 0 < θ) (hT : 0 < T) (hk0 : ∀ v, 0 ≤ k v)
    {R : ℝ → ℝ} {η : ℝ} (hη : 0 ≤ η) (hR : ∀ y ∈ s, y ≠ 0 → |R y| ≤ η) :
    let m := fun y => bandMass W (p x) (n x) (a y x)
    |∫ u, bandA k θ s 0 (fun y => a y x) m T R u ∂biasMeasure| ≤ η := by
  intro m
  let c := fun y => bandLabelAverage s W p n a k θ T y x
  obtain ⟨hc,hm⟩ := band_label_mass hf hw hk hi hs hone hθ hT hk0
  have he : (∑ y ∈ s with y ≠ 0, c y * R y) =
      ∫ u, bandA k θ s 0 (fun y => a y x) m T R u ∂biasMeasure :=
    band_label_sum hf hw hk hi hs hone hθ hT hk0 R
  rw [← he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_of_le_one_left hη hm)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y hy => ?_
  obtain ⟨hy,hne⟩ := Finset.mem_filter.mp hy
  have hc' : 0 ≤ c y := hc y hy hne
  rw [abs_mul,abs_of_nonneg hc']
  exact mul_le_mul_of_nonneg_left (hR y hy hne) hc'

end RemovableSingularityLean.Weights
