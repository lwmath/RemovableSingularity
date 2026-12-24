/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPointwise
public import RemovableSingularityLean.IntrinsicFlux.FluxIntegrate
import RemovableSingularityLean.IntrinsicFlux.FluxWeight
import RemovableSingularityLean.IntrinsicFlux.FluxEnergy
import Mathlib.Tactic.Linarith

/-!
# The absolute and quadratic defect estimate along a ray

§5. On any closed segment starting at the core radius,
integrate the pointwise absorption inequality for the Lipschitz test.
The terminal term is nonnegative. Only the initial trace remains.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

open MeasureTheory
open scoped NNReal ContDiff

theorem flux_absorb {T H l : ℝ} {K j m f : ℝ → ℝ} {L : ℝ≥0}
    (hj : j 0 = 0) (hm : m 0 = 1)
    (hj' : ∀ t ∈ Icc 0 T, HasDerivAt j (m t) t)
    (hm' : ∀ t ∈ Icc 0 T, HasDerivAt m (-K t * j t) t)
    (hH : 0 ≤ H) (hK : ∀ t ∈ Icc 0 T, K t ≤ H) (hsmall : H * T^2 ≤ 1 / 8)
    (hl : 0 < l) (hlt : l ≤ T)
    (hjc : ∀ t ∈ Icc l T, ContDiffAt ℝ 1 j t) (hmc : ∀ t ∈ Icc l T, ContDiffAt ℝ 1 m t)
    (hKc : ContinuousOn K (Icc l T))
    (hlast : ∀ t ∈ Icc l T, ∀ r ∈ Icc (t - (l+t)/4) t, -(8 / (l+t)^2) ≤ K r)
    (hf : LipschitzOnWith L f (Icc l T)) :
    let u := fluxDefect j m l
    (∫ t in l..T, j t * (f t ^ 2 * (|u t| / (l+t) + u t ^ 2))) ≤
      16 * (f l ^ 2 * (j l * fluxCorrected j m l H l)) +
      ∫ t in l..T, j t * (256 * (deriv f t)^2 + (16 * |K t| + 136 * H) * (f t)^2) := by
  intro u
  have ht := hl.trans_le hlt
  have hp (t) (h : t ∈ Icc l T) : 0 < j t :=
    (half_pos (hl.trans_le h.1)).trans_le
      (mass_jacobi_lower hj hm hj' hm' hH hK hsmall t ⟨hl.le.trans h.1,h.2⟩)
  have hc : ContinuousOn j (Icc l T) := fun t h => (hjc t h).continuousAt.continuousWithinAt
  have hcm : ContinuousOn m (Icc l T) := fun t h => (hmc t h).continuousAt.continuousWithinAt
  have hs : ContinuousOn (fun t => l + t) (Icc l T) := continuousOn_const.add continuousOn_id
  have hn (t) (h : t ∈ Icc l T) : l + t ≠ 0 := (add_pos hl (hl.trans_le h.1)).ne'
  have hu : ContinuousOn u (Icc l T) :=
    (hcm.div hc (fun t h => (hp t h).ne')).sub (continuousOn_const.div hs hn)
  have hA : IntervalIntegrable (fun t => j t * (f t ^ 2 * (|u t| / (l+t) + u t ^ 2)))
      volume l T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hlt]
    exact hc.mul ((hf.continuousOn.pow 2).mul ((hu.abs.div hs hn).add (hu.pow 2)))
  obtain ⟨hB,hf'⟩ := flux_energy (H := H) hlt hc hKc hf
  obtain ⟨M,hM⟩ := flux_weight_lipschitz (H := H) hl hlt hjc hmc hp hf
  refine flux_integrate hlt hM hA hB ?_ ?_
  · obtain ⟨hjp,_,_,_,hn',_⟩ := flux_corrected_bounds hj hm hj' hm' hH hK hsmall hl
      (by linarith only [hlt,ht]) (hlast T (right_mem_Icc.mpr hlt))
    exact mul_nonneg (sq_nonneg _) (mul_nonneg hjp.le hn')
  filter_upwards [ae_restrict_mem measurableSet_Ioo,hf'] with t h hft
  have hi : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right h.2.le
  exact flux_pointwise hj hm (fun r hr => hj' r (hi hr)) (fun r hr => hm' r (hi hr))
    hH (fun r hr => hK r (hi hr))
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hl.trans h.1).le h.2.le 2) hH).trans hsmall)
    hl h.1.le (hlast t (Ioo_subset_Icc_self h)) hft

end RemovableSingularityLean.IntrinsicFlux
