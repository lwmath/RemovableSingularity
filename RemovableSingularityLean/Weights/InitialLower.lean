/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialWeight
public import RemovableSingularityLean.RemovalCriteria.GrowthAnnulusArea
import Mathlib.Tactic.Linarith

/-!
# The annulus realizing the lower mass bound

§6. Retain the outer sphere of the dyadic annulus.
This half-open annulus lies inside the open band, so the lower
bound needs no assertion about the area of a level set.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real RemovalCriteria MeasureTheory Set
open scoped Topology ENNReal

local notation "μ" => surfaceMeasure E3

theorem initial_annulus {j : ℕ} {x : E3} (hx : x ∈ growthAnnulus j) :
    0 < ‖x‖ ∧ initialScale j ≤ logRadius x ∧ logRadius x < initialScale j + log 2 := by
  have hn : 0 < ‖x‖ := (half_pos (exp_pos _)).trans hx.1
  have hu := log_le_log hn hx.2
  have hl := log_lt_log (half_pos (exp_pos _)) hx.1
  rw [log_div (exp_pos _).ne' two_ne_zero, log_exp] at hl
  rw [growthRadius, log_exp] at hu
  unfold logRadius initialScale
  exact ⟨hn,by linarith only [hu],by linarith only [hl]⟩

theorem initial_lower {S : Set E3} {α ε : ℝ} {j : ℕ}
    (ha : α ≤ 2) (he : 0 ≤ ε) (hj : 2 * log 2 < initialScale j)
    (hp : 0 < dyadicWeight (growthArea S) α j)
    (hi : IntegrableOn (initialKernel α ε (initialScale j))
      (S ∩ initialBand (initialScale j) 0) μ) :
    exp (-2 * ε) * dyadicWeight (growthArea S) α j ≤ initialMass S α ε (initialScale j) := by
  have hμ : μ (S ∩ growthAnnulus j) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h => ?_
    rw [growth_area_eq, measureReal_def, h, ENNReal.toReal_top, mul_zero] at hp
    exact lt_irrefl _ hp
  have hsub : S ∩ growthAnnulus j ⊆ S ∩ initialBand (initialScale j) 0 := by
    intro x hx
    obtain ⟨hn,hl,hu⟩ := initial_annulus hx.2
    exact ⟨hx.1,hn,by linarith only [hl,hj,log_pos one_lt_two],by linarith only [hu,hj]⟩
  have hm : MeasurableSet (growthAnnulus j) :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  obtain ⟨hint,h⟩ := growth_annulus_area ha S j hμ
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans ?_
  rw [← integral_const_mul]
  refine (integral_mono_ae (hint.const_mul _) (hi.mono_set hsub) ?_).trans
    (setIntegral_mono_set hi (.of_forall (initial_kernel_nonneg _ _ _)) (ae_of_all _ fun _ hx => hsub hx))
  refine (ae_restrict_of_ae_restrict_of_subset inter_subset_right (ae_restrict_mem hm)).mono ?_
  intro x hx
  obtain ⟨_,hl,hu⟩ := initial_annulus hx
  dsimp only
  rw [initialKernel,mul_comm (exp _)]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (rpow_nonneg (norm_nonneg _) _)
  have ht : logRadius x - initialScale j ≤ 1 := by
    linarith only [hu, log_le_sub_one_of_pos (show (0:ℝ) < 2 from zero_lt_two)]
  have hs : √(1 + (logRadius x - initialScale j) ^ 2) ≤ 2 := by
    apply (sqrt_le_left zero_lt_two.le).mpr
    nlinarith only [sq_le_sq' (show -1 ≤ logRadius x - initialScale j by linarith only [hl]) ht]
  linarith only [mul_le_mul_of_nonneg_left hs he]

end RemovableSingularityLean.Weights
