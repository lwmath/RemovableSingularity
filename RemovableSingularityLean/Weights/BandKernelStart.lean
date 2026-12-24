/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMeanDerivative
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

/-!
# The kernel integral from zero

§6. The zero endpoint argument of the private
fixed_mass_gap in OrderedLine.Crossing only needs an upper
bound on the support. Keep the cumulative value at b.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

theorem band_kernel_start {k : ℝ → ℝ} {B θ σ b : ℝ}
    (hk : Continuous k) (hi : Integrable k) (hs : Function.support k ⊆ Iic B)
    (hone : ∫ v, k v = 1) (hσ : 0 < σ) (hθ : 0 < θ) (hab : 0 < b) :
    let f := fun t : ℝ => k (-log (σ * t ^ θ)) * (θ / t)
    IntegrableOn f (Ioc 0 b) ∧ bandKernelTail k θ σ 0 b =
      1 - cumulative k (-log (σ * b ^ θ)) := by
  intro f
  change IntegrableOn f (Ioc 0 b) ∧ (∫ t in Ioc 0 b, f t) = _
  have hint {c : ℝ} (hc : 0 < c) : IntegrableOn f (Set.Ioc c b) := by
    have hc' : ContinuousOn f (Set.Icc c b) := by
      have hp (t : ℝ) (ht : t ∈ Set.Icc c b) := hc.trans_le ht.1
      refine ContinuousOn.mul (hk.comp_continuousOn ?_)
        (continuousOn_const.div continuousOn_id (fun t ht => (hp t ht).ne'))
      exact ((continuousOn_const.mul (continuousOn_id.rpow_const (fun _ _ => Or.inr hθ.le))).log
        (fun t ht => (mul_pos hσ (rpow_pos_of_pos (hp t ht) _)).ne')).neg
    exact hc'.integrableOn_Icc.mono Set.Ioc_subset_Icc_self le_rfl
  let d := min b ((exp (-(B + 1)) / σ) ^ θ⁻¹)
  have hd : 0 < d := lt_min hab (rpow_pos_of_pos (div_pos (exp_pos _) hσ) _)
  have hdb : d ≤ b := min_le_left _ _
  have hlarge (t : ℝ) (ht : t ∈ Set.Ioc 0 d) : B < -log (σ * t ^ θ) := by
    have h := (le_rpow_inv_iff_of_pos ht.1.le (div_pos (exp_pos _) hσ).le hθ).mp
      (ht.2.trans (min_le_right b ((exp (-(B + 1)) / σ) ^ θ⁻¹)))
    have hl := log_le_log (mul_pos hσ (rpow_pos_of_pos ht.1 _)) ((le_div_iff₀' hσ).mp h)
    rw [log_exp] at hl
    linarith only [hl]
  have hz : ∀ t ∈ Set.Ioc 0 d, f t = 0 := by
    intro t ht
    have h : k (-log (σ * t ^ θ)) = 0 :=
      Classical.byContradiction fun hn => (hlarge t ht).not_ge (hs hn)
    exact mul_eq_zero_of_left h _
  have hz' : IntegrableOn f (Set.Ioc 0 d) :=
    integrableOn_zero.congr_fun (fun t ht => (hz t ht).symm) measurableSet_Ioc
  have hK : cumulative k (-log (σ * d ^ θ)) = 1 := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans hone
    exact fun v hv => Classical.byContradiction fun hn =>
      hv ((hs hn).trans (hlarge d ⟨hd, le_rfl⟩).le)
  rw [← Set.Ioc_union_Ioc_eq_Ioc hd.le hdb, setIntegral_union
    (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hz' (hint hd),
    setIntegral_eq_zero_of_forall_eq_zero hz, zero_add, ← hK]
  exact ⟨hz'.union (hint hd), integral_fixed_mass hk hi hσ hd hdb θ⟩

end RemovableSingularityLean.Weights
