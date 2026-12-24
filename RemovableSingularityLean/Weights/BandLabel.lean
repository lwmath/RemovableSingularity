/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFractionInputs
public import RemovableSingularityLean.Weights.BandFractionDifferentiate
public import RemovableSingularityLean.Weights.BandCoefficients

/-!
# The derivative of the individual jump coefficient at a fixed bias

§6. Use the actual boundary operator on the indicator of
a single label. The cutoff is locally constant at a strict entry.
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

@[expose] noncomputable def bandLabel (s : Finset ℝ) (W : E3 → ℝ)
    (p n : E3 → E3) (a : ℝ → E3 → ℝ) (k : ℝ → ℝ) (θ T y : ℝ)
    (u : Bias) (z : E3) : ℝ :=
  bandA k θ s 0 (fun b => a b z) (fun b => bandMass W (p z) (n z) (a b z))
    T (fun b => if b = y then (1:ℝ) else 0) u

theorem band_label_value (hy : y ∈ s) (hne : y ≠ 0) (u : Bias) (z : E3) :
    let w := fun b z => bandMass W (p z) (n z) (a b z)
    let t := fun z => entryTime 0 (a y z) u
    let σ := fun z => ∑ b ∈ s with entryTime 0 (a b z) u < t z, w b z
    bandLabel s W p n a k θ T y u z =
      if t z < T then bandJump k θ (σ z) (w y z) (t z) else 0 := by
  intro w t σ
  unfold bandLabel bandA bandBoundary
  by_cases hlt : t z < T
  · rw [ite_eq_left hlt, Finset.sum_eq_single y]
    · simp [t,σ,w]
    · intro b _ h
      simp [h]
    · exact fun h => (h (Finset.mem_filter.mpr ⟨hy,hne,hlt⟩)).elim
  rw [ite_eq_right hlt]
  refine Finset.sum_eq_zero fun b hb => ?_
  have h : b ≠ y := by
    rintro rfl
    exact hlt (Finset.mem_filter.mp hb).2.2
  simp [h]

end RemovableSingularityLean.Weights
