/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLineInterior
public import RemovableSingularityLean.Weights.BandLineDrop
public import RemovableSingularityLean.Weights.BandFrozenScale
import Mathlib.Tactic.Positivity

/-!
# Freezing the data at the first point of the path

§6. The fields on the line are constant along each labelled
trajectory. Their values away from the images play no role.
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

open Finset
variable {s : Finset ℝ} {a m k : ℝ → ℝ} {θ J L T : ℝ}

@[expose] noncomputable def bandFrozen (s : Finset ℝ) (P : ℝ → ℝ → ℝ)
    (B : ℝ) (V : ℝ → E3) (t z : ℝ) : E3 :=
  B⁻¹ • V (Function.invFunOn (P t) (s : Set ℝ) z)

variable {P : ℝ → ℝ → ℝ} {B t : ℝ}

theorem band_frozen_at (ha : Set.InjOn (P t) s) (V : ℝ → E3) (B : ℝ)
    {j : ℝ} (hj : j ∈ s) :
    bandFrozen s P B V t (P t j) = B⁻¹ • V j := by
  rw [bandFrozen,ha.leftInvOn_invFunOn hj]

theorem band_frozen_norm (ha : Set.InjOn (P t) s) {V : ℝ → E3} (hB : 0 < B)
    {j : ℝ} (hj : j ∈ s) (hV : ‖V j‖ ≤ B) :
    ‖bandFrozen s P B V t (P t j)‖ ≤ 1 := by
  rw [band_frozen_at ha V B hj,norm_smul,norm_inv,Real.norm_of_nonneg hB.le]
  exact (inv_mul_le_iff₀ hB).mpr (by rwa [mul_one])

theorem band_frozen_line (ha : Set.InjOn (P t) s) (h0 : P t 0 = 0)
    (hz : (0:ℝ) ∈ s) (hm : ∀ y ∈ s.image (P t), 0 < m y)
    (hk : Continuous k) (hi : Integrable k) (hB : 0 < B)
    (V Y : ℝ → E3) (θ T : ℝ) :
    let b := P t
    (∫ u, bandH k θ s b (m ∘ b) T V u ∂biasMeasure) =
      B • interiorAverage (s.image b) m k θ T (bandFrozen s P B V t) (b 0) ∧
    (∫ u, bandA k θ s 0 b (m ∘ b) T Y u ∂biasMeasure) =
      B • vectorDropAverage (s.image b) m k θ T (bandFrozen s P B Y t) (b 0) := by
  intro b
  rw [← band_line_interior ha h0,← band_line_drop ha h0 hz hm hk hi]
  have h (W : ℝ → E3) (j) (hj : j ∈ s) :
      W j = B • (bandFrozen s P B W t ∘ P t) j := by
    rw [Function.comp_apply,band_frozen_at ha W B hj,smul_inv_smul₀ hB.ne']
  exact ⟨band_frozen_interior (h V) _ _ _ _ _,band_frozen_drop (fun j hj _ => h Y j hj) _ _ _ _ _⟩

end RemovableSingularityLean.Weights
