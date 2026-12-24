/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabelAverageDerivative
public import RemovableSingularityLean.Weights.BandLabelContraction
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Separating the trace contraction from the derivative of the bias average
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {s : Finset ℝ} {m k : ℝ → ℝ} {L J θ T d A D : ℝ}
variable {P : Bilin} {Y : ℝ → E3} {y : ℝ} {C : ℝ}
variable {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3}
  {p n : E3 → E3} {a : ℝ → E3 → ℝ} {W : E3 → ℝ}
open InnerProductSpace
variable {F : E3 → E3 → ℝ} {ν : E3} {V Z : ℝ → E3} {ε B : ℝ}

theorem band_label_pairing (hf : bandFrame S M δ i x p n s a)
    (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hreg : bandRegular E3 S (countDomain S M δ i) W)
    (hk : Continuous k) (hi : Integrable k) (θ : ℝ) (ht : 0 < T)
    (hr : ∀ y ∈ s, y ≠ 0 → bandLabelRegular s a T y x) (P : Bilin) :
    let w := fun b z => bandMass W (p z) (n z) (a b z)
    let Y := fun y => bandRaise x (bandHeightForm p a x y)
    (∑ y ∈ s with y ≠ 0, -P (Y y)
      (bandRaise x (fderiv ℝ (bandLabelAverage s W p n a k θ T y) x))) -
    (∑ y ∈ s with y ≠ 0, -P (Y y) (bandRaise x (bandLabelTrace s a w k θ T y x))) =
      ∫ u, bandLabelContraction s W p n a k θ T P x u ∂biasMeasure := by
  intro w Y
  let d := fun y u => fderiv ℝ (bandLabel s W p n a k θ T y u) x
  let Q := fun y => (-P (Y y)).comp (bandRaise x)
  have hd (y) (hy : y ∈ s) (hne : y ≠ 0) :=
    band_label_average_derivative hf hw hreg hy hne hk hi θ ht (hr y hy hne)
  have hi' (y) (hy : y ∈ s.filter fun b => b ≠ 0) :
      Integrable (fun u => Q y (d y u)) biasMeasure := by
    obtain ⟨hy,hne⟩ := Finset.mem_filter.mp hy
    exact (Q y).integrable_comp (hd y hy hne).1
  rw [← Finset.sum_sub_distrib]
  refine Eq.trans ?_ (integral_finsetSum _ hi').symm
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨hy,hne⟩ := Finset.mem_filter.mp hy
  obtain ⟨h₁,h₂⟩ := hd y hy hne
  change Q y (fderiv ℝ (bandLabelAverage s W p n a k θ T y) x) -
    Q y (bandLabelTrace s a w k θ T y x) = _
  rw [h₂.fderiv, map_add, add_sub_cancel_right]
  exact ((Q y).integral_comp_comm h₁).symm

end RemovableSingularityLean.Weights
