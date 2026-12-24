/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabelDerivative
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Contracting the derivatives of the moving label coefficients

The cutoff now belongs to each coefficient. For almost every fixed
bias it contributes no derivative. Its movement in the bias integral
is a separate contribution.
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

@[expose] noncomputable def bandLabelContraction (s : Finset ℝ) (W : E3 → ℝ)
    (p n : E3 → E3) (a : ℝ → E3 → ℝ) (k : ℝ → ℝ) (θ T : ℝ)
    (P : Bilin) (x : E3) (u : Bias) : ℝ :=
  ∑ y ∈ s with y ≠ 0, -P (bandRaise x (bandHeightForm p a x y))
    (bandRaise x (fderiv ℝ (bandLabel s W p n a k θ T y u) x))

theorem band_label_contraction (hf : bandFrame S M δ i x p n s a)
    (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hreg : bandRegular E3 S (countDomain S M δ i) W)
    (hk : ContDiff ℝ 1 k) (hi : Integrable k) (θ : ℝ) (ht : 0 < T) (P : Bilin) :
    ∀ᵐ u ∂biasMeasure,
      (∀ y ∈ s, y ≠ 0 → DifferentiableAt ℝ (bandLabel s W p n a k θ T y u) x) ∧
      bandLabelContraction s W p n a k θ T P x u =
        bandActiveContraction s W p n a k θ T P x u := by
  filter_upwards [ae_good_entries s 0 (WithTop.coe_pos.mpr ht)] with u hu
  have hd (y) (hy : y ∈ s) (hne : y ≠ 0) := band_label_derivative hf hw hreg hy hne hu.1
    (show entryTime 0 y u ≠ T from fun h => hu.2 y hy (congrArg WithTop.some h)) hk hi θ
  refine ⟨fun y hy hne => (hd y hy hne).2.differentiableAt,?_⟩
  unfold bandLabelContraction bandActiveContraction
  rw [← Finset.filter_filter, Finset.sum_filter (p := fun y => (entryTime 0 y u : WithTop ℝ) < ↑T)]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨hy,hne⟩ := Finset.mem_filter.mp hy
  obtain ⟨hint,hder⟩ := hd y hy hne
  rw [hder.fderiv]
  simp only [WithTop.coe_lt_coe]
  split
  · let Q := (-P (bandRaise x (bandHeightForm p a x y))).comp (bandRaise x)
    exact (Q.integral_comp_comm hint).symm
  · simp

end RemovableSingularityLean.Weights
