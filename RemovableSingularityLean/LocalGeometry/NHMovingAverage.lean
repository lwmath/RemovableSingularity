/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBMomentScale
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Averaging fixed translations on an interior disk

§2. Integrate the uniform translation estimate over all
increments of length below the averaging radius. Compactness
inside the original disk gives the integrability needed for Fubini.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory
open scoped ENNReal

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {F : Type*} [NormedAddCommGroup F] {H : E → F} {R d C s : ℝ} {n : ℕ}

/-- The product disk stays strictly inside the domain of continuity. -/
theorem nh_moving_continuous (hR : R + s < 1)
    (hc : ContinuousOn H (ball 0 1)) (n : ℕ) :
    ContinuousOn (fun p : E × E => ‖H (p.1 + p.2) - H p.1‖ ^ n)
      (closedBall 0 R ×ˢ closedBall 0 s) := by
  apply ContinuousOn.pow
  apply ContinuousOn.norm
  refine ContinuousOn.sub (hc.comp (continuous_fst.add continuous_snd).continuousOn ?_)
    (hc.comp continuous_fst.continuousOn ?_)
  · intro p hp
    rw [mem_ball_zero_iff]
    exact (norm_add_le ..).trans_lt ((add_le_add (mem_closedBall_zero_iff.mp hp.1)
      (mem_closedBall_zero_iff.mp hp.2)).trans_lt hR)
  · intro p hp
    have hs := (norm_nonneg _).trans (mem_closedBall_zero_iff.mp hp.2)
    exact closedBall_subset_ball ((le_add_of_nonneg_right hs).trans_lt hR) hp.1

theorem nh_moving_average (hR : R + d < 1) (hs : s ≤ d) (hC : 0 < C)
    (hc : ContinuousOn H (ball 0 1))
    (hf : ∀ z : E, ‖z‖ ≤ d → (∫ x in ball 0 R, ‖H (x+z) - H x‖ ^ n) ≤ C * ‖z‖ ^ n) :
    let A := fun x => ∫ z in ball 0 s, ‖H (x+z) - H x‖ ^ n
    IntegrableOn A (ball 0 R) ∧
    (∫ x in ball 0 R, A x) ≤ volume.real (ball (0 : E) s) * (C * s ^ n) := by
  intro A
  let G := fun x z => ‖H (x+z) - H x‖ ^ n
  have hi : Integrable (Function.uncurry G)
      ((volume.restrict (ball 0 R)).prod (volume.restrict (ball 0 s))) := by
    rw [Measure.prod_restrict]
    have h := nh_moving_continuous (R := R) (s := s) (by linarith) hc n
    exact (h.integrableOn_compact ((isCompact_closedBall _ _).prod
      (isCompact_closedBall _ _))).mono_set (prod_mono ball_subset_closedBall ball_subset_closedBall)
  refine ⟨hi.integral_prod_left,?_⟩
  unfold A
  rw [integral_integral_swap (f := G) hi, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on hi.integral_prod_right (integrableOn_const measure_ball_ne_top)
    measurableSet_ball fun z hz => ?_
  have hz' := (mem_ball_zero_iff.mp hz).le
  exact (hf z (hz'.trans hs)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz' n) hC.le)

end RemovableSingularityLean.LocalGeometry
