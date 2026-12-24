/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabelOrder
public import RemovableSingularityLean.Weights.BandLabelSlices

/-!
# Moving intervals for a single coefficient of the actual boundary operator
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

@[expose] noncomputable def bandLabelAverage (s : Finset ℝ) (W : E3 → ℝ)
    (p n : E3 → E3) (a : ℝ → E3 → ℝ) (k : ℝ → ℝ) (θ T y : ℝ) (z : E3) : ℝ :=
  ∫ u, bandLabel s W p n a k θ T y u z ∂biasMeasure

theorem band_label_average (hf : bandFrame S M δ i x p n s a)
    (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hreg : bandRegular E3 S (countDomain S M δ i) W)
    (hy : y ∈ s) (hne : y ≠ 0) (hi : Integrable k) (θ : ℝ) (ht : 0 < T) :
    ∀ᶠ z in 𝓝 x,
      let m := fun b => bandMass W (p z) (n z) (a b z)
      let r := fun b => a b z
      let h := 1 - |r y| / T
      let f := bandSideJump r m k θ y (bandSideBase s m y)
      let g := bandSideChange s r m k θ y
      Integrable (fun u => bandLabel s W p n a k θ T y u z) biasMeasure ∧
        bandLabelAverage s W p n a k θ T y z =
          bandSlice 0 h f + ∑ b ∈ bandOpposite s y, bandSlice (bandMeeting r y b) h (g b) := by
  filter_upwards [band_label_order hf hw hreg] with z hz
  exact band_label_slices hz.1 hf.2.2.2.2.2.2.2.1 hz.2.1 hy hne hz.2.2 hi θ ht

end RemovableSingularityLean.Weights
