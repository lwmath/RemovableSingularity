/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthPower
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-!
# Weighted area on a dyadic annulus

§3. The radial power is bounded above and below by its
values at the two boundary radii. The outer value times the area is
exactly the dyadic weight.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open MeasureTheory Set Real

private theorem growth_annulus_measurable (j : ℕ) : MeasurableSet (growthAnnulus j) :=
  (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

theorem growth_area_eq (s : ℝ) (S : Set E3) (j : ℕ) :
    dyadicWeight (growthArea S) s j =
      growthRadius j ^ (s - 2) * (surfaceMeasure E3).real (S ∩ growthAnnulus j) := by
  unfold dyadicWeight growthArea growthRadius
  rw [measureReal_restrict_apply (growth_annulus_measurable j), inter_comm,
    ← mul_assoc, ← exp_add, ← Real.exp_mul]
  congr 2
  ring

theorem growth_annulus_area {s : ℝ} (hs : s ≤ 2) (S : Set E3) (j : ℕ)
    (hμ : surfaceMeasure E3 (S ∩ growthAnnulus j) < ⊤) :
    IntegrableOn (fun x => ‖x‖ ^ (s - 2)) (S ∩ growthAnnulus j) (surfaceMeasure E3) ∧
    dyadicWeight (growthArea S) s j ≤
      ∫ x in S ∩ growthAnnulus j, ‖x‖ ^ (s - 2) ∂surfaceMeasure E3 := by
  have hr : 0 < growthRadius j / 2 := half_pos (exp_pos _)
  have ha : ∀ᵐ x ∂(surfaceMeasure E3).restrict (S ∩ growthAnnulus j),
      x ∈ growthAnnulus j :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right
      (ae_restrict_mem (growth_annulus_measurable j))
  have hi : IntegrableOn (fun x => ‖x‖ ^ (s - 2)) (S ∩ growthAnnulus j) (surfaceMeasure E3) := by
    refine Integrable.mono_nonneg (integrableOn_const (C := (growthRadius j / 2) ^ (s - 2)) hμ.ne)
      (measurable_norm.pow_const (s - 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg x) _) ?_
    exact ha.mono fun _ hx => Real.rpow_le_rpow_of_nonpos hr hx.1.le (sub_nonpos.mpr hs)
  refine ⟨hi, ?_⟩
  rw [growth_area_eq, mul_comm, ← smul_eq_mul, ← setIntegral_const]
  exact integral_mono_ae (integrableOn_const hμ.ne) hi <| ha.mono fun _ hx =>
    Real.rpow_le_rpow_of_nonpos (hr.trans hx.1) hx.2 (sub_nonpos.mpr hs)

end RemovableSingularityLean.RemovalCriteria
