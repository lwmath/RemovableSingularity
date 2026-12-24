/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFractionContraction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The pointwise cost of differentiating the kernel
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

theorem band_kernel_cost (hm : ∀ z ∈ s, 0 < m z) (h0 : (0 : ℝ) ∈ s)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hd : 0 < d) (hD : 0 < D) (hA : 0 < A)
    (hP : ∀ v w, |P v w| ≤ D * ‖v‖ * ‖w‖)
    (hY : ∀ b ∈ s, b ≠ 0 → d * ‖Y b‖ ≤ A)
    (hV : ∀ b ∈ s, d * ‖V b‖ ≤ B)
    (hy : y ∈ s) (hne : y ≠ 0) (u : Bias) {q : ℝ} (hq : 0 ≤ q) :
    |bandKernelTerm s m k θ P Y V y u q| ≤
      entryDensity s m (fun w => |deriv k w|) θ 0 y u q * (D*A*(B+A)/d^2) := by
  have hb : ∀ b ∈ s, ‖V b‖ ≤ B / d := fun b h => (le_div_iff₀' hd).mpr (hV b h)
  have ha := (le_div_iff₀' hd).mpr (hY y hy hne)
  have hl := norm_entryMean_le hm h0 hb hy hne u hq
  have ht : ‖θ • Y y‖ ≤ A/d := by
    rw [norm_smul,Real.norm_of_nonneg hθ.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hθ').trans ha
  have hσ := entryMass_pos hm h0 hne u hq
  unfold bandKernelTerm entryDensity
  rw [abs_mul,abs_div,abs_of_pos hσ]
  refine mul_le_mul_of_nonneg_left ((hP _ _).trans ?_) (div_nonneg (abs_nonneg _) hσ.le)
  calc
    _ ≤ D * (A/d) * (B/d+A/d) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha hD.le)
        ((norm_add_le _ _).trans (add_le_add hl ht)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end RemovableSingularityLean.Weights
