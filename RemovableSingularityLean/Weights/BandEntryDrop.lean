/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFrame
public import RemovableSingularityLean.Weights.BandCoefficients
public import RemovableSingularityLean.OrderedLine.PerturbLimits

/-!
# Jump coefficients on the actual labels

§6. Integrate over the admitted mass of each
noncentral label. The strict preceding set and the strict cutoff
agree with the coefficients in the surface recurrence.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {s : Finset ℝ} {m k : ℝ → ℝ} {L J θ T d A D : ℝ}
variable {P : Bilin} {Y : ℝ → E3} {b : ℝ × ℝ}

variable {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3}
  {p n : E3 → E3} {a : ℝ → E3 → ℝ} {W : E3 → ℝ}

theorem band_entry_drop (hf : bandFrame S M δ i x p n s a)
    (hm : ∀ y ∈ s, 0 < m y) (hk : Continuous k) (hi : Integrable k)
    (θ T : ℝ) (Y : ℝ → E3) (u : Bias) :
    bandA k θ s 0 (fun y => a y x) m T Y u =
      ∑ y ∈ s with y ≠ 0, entryDrop s m k θ T 0 y u • Y y := by
  obtain ⟨_,_,_,_,_,_,_,hx,_,ha,_⟩ := hf
  unfold bandA bandBoundary
  rw [← Finset.filter_filter]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y hy
  obtain ⟨hy',hne⟩ := Finset.mem_filter.mp hy
  have he : (s.filter fun z => entryTime 0 (a z x) u < entryTime 0 (a y x) u) =
      preceding s 0 y u := by
    exact Finset.filter_congr fun z hz => by rw [ha z hz,ha y hy']
  rw [he]
  simp only [ha y hy']
  rw [entryDrop,integral_entryDensity_eq_massDrop hm hx hy' hne hk hi θ u,
    entryMass,add_zero]
  split
  · rfl
  rw [zero_smul]

end RemovableSingularityLean.Weights
