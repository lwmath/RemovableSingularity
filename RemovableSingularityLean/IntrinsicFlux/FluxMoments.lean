/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTraceBound
public import RemovableSingularityLean.IntrinsicFlux.FluxRay
import Mathlib.Tactic.Linarith

/-!
# Two radial moments with the curvature energy

§5. Include the trace itself in the estimate and
replace absolute Gauss curvature by half the squared curvature norm.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

open MeasureTheory
open scoped NNReal

theorem flux_moments {l T C H : ℝ} {j m f q K : ℝ → ℝ} {L : ℝ≥0}
    (hl : 0 < l) (ht : 2*l ≤ T) (hH : 0 ≤ H)
    (hj : ∀ t ∈ Icc l T, HasDerivAt j (m t) t)
    (hm : ∀ t ∈ Icc l T, 0 < m t) (hn : ∀ t ∈ Icc l T, 0 ≤ j t)
    (hf : LipschitzOnWith L f (Icc l T)) (hq : ContinuousOn q (Icc l T))
    (hC : 0 ≤ C) (hc : ∀ t ∈ Icc l (2*l), 2 * f t ^ 2 / l ^ 2 ≤ C * (1 + q t ^ 2) * f t ^ 2)
    (hK : ContinuousOn K (Icc l T)) (hk : ∀ t ∈ Icc l T, |K t| ≤ q t ^ 2 / 2)
    (hray :
      let u := fluxDefect j m l
      (∫ t in l..T, j t * (f t ^ 2 * (|u t| / (l+t) + u t ^ 2))) ≤
        64 * (f l ^ 2 * (j l / l)) +
        ∫ t in l..T, j t * (256 * (deriv f t)^2 + (16 * |K t| + 136 * H) * (f t)^2)) :
    let u := fluxDefect j m l
    f l ^ 2 * (j l / l) + (∫ t in l..T, j t * (f t ^ 2 * (|u t| / (l+t) + u t ^ 2))) ≤
      (65 * (1 + C) + (256 + 136 * H)) *
        ∫ t in l..T, j t * ((deriv f t)^2 + (1 + q t ^ 2) * f t ^ 2) := by
  intro u
  have hlt : l ≤ T := by linarith only [hl,ht]
  have hjc : ContinuousOn j (Icc l T) := fun t h => (hj t h).continuousAt.continuousWithinAt
  obtain ⟨he,htr⟩ := flux_trace_bound hl ht hj hm hn hf hq hC hc
  have hb := (flux_energy (H := H) hlt hjc hK hf).1
  have hcomp :
      (∫ t in l..T, j t * (256 * (deriv f t)^2 + (16 * |K t| + 136 * H) * (f t)^2)) ≤
      (256 + 136 * H) * ∫ t in l..T, j t * ((deriv f t)^2 + (1 + q t ^ 2) * f t ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hlt hb (he.const_mul _) ?_
    intro t h
    change j t * _ ≤ (256 + 136 * H) * (j t * _)
    rw [mul_left_comm (256 + 136 * H),mul_add (256 + 136 * H),← mul_assoc _ (1 + q t ^ 2)]
    refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))) (hn t h)
    · linarith only [hH]
    linarith only [hk t h,sq_nonneg (q t),mul_nonneg hH (sq_nonneg (q t))]
  dsimp only at hray htr
  unfold u
  linarith only [hcomp,hray,htr]

end RemovableSingularityLean.IntrinsicFlux
