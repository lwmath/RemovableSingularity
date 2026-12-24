/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPrimitive
import RemovableSingularityLean.OrderedLine.PerturbLimits
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integrating the update on an interval of constant mass

§6. The left endpoint may be zero. In that case the
primitive and the deficit both vanish near that endpoint. The
positive upper endpoint is kept in the formula.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology ContDiff Interval

theorem band_primitive_integral {k : ℝ → ℝ} {B θ σ T : ℝ}
    (hi : Integrable k) (hs : Function.support k ⊆ Iic B)
    (hone : ∫ v, k v = 1) (hθ : 0 < θ) (hm : 0 < σ) (hT : 0 < T) :
    let f := fun t : ℝ => θ * ((cumulative k (-log (σ * t ^ θ)) - 1) / t)
    IntegrableOn f (Ioc 0 T) ∧ (∫ t in Ioc 0 T, f t) =
      bandPrimitive k B (-log (σ * T ^ θ)) := by
  intro f
  let d := min T ((exp (-B) / σ) ^ θ⁻¹)
  have hd : 0 < d := lt_min hT (rpow_pos_of_pos (div_pos (exp_pos _) hm) _)
  have hdT : d ≤ T := min_le_left _ _
  have hlu (t : ℝ) (ht : t ∈ Ioc 0 d) : B ≤ -log (σ * t ^ θ) := by
    have hl := (le_rpow_inv_iff_of_pos ht.1.le (div_pos (exp_pos (-B)) hm).le hθ).mp
      (ht.2.trans (min_le_right _ _))
    rw [le_neg,log_le_iff_le_exp (mul_pos hm (rpow_pos_of_pos ht.1 _))]
    exact (le_div_iff₀' hm).mp hl
  have hz (t : ℝ) (ht : t ∈ Ioc 0 d) : f t = 0 := by
    have hc : cumulative k (-log (σ * t ^ θ)) = 1 := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans hone
      exact fun v hv => Classical.byContradiction fun hn => hv ((hs hn).trans (hlu t ht))
    simp only [f,hc,sub_self,zero_div,mul_zero]
  have hi₀ : IntegrableOn f (Ioc 0 d) :=
    integrableOn_zero.congr_fun (fun t ht => (hz t ht).symm) measurableSet_Ioc
  have hpos (t : ℝ) (ht : t ∈ Icc d T) := hd.trans_le ht.1
  have hcont : ContinuousOn f (Icc d T) := by
    have hu : ContinuousOn (fun t : ℝ => -log (σ * t ^ θ)) (Icc d T) :=
      ((continuousOn_const.mul (continuousOn_id.rpow_const (fun _ _ => Or.inr hθ.le))).log
        (fun t ht => (mul_pos hm (rpow_pos_of_pos (hpos t ht) _)).ne')).neg
    exact continuousOn_const.mul (((continuous_cumulative hi).comp_continuousOn hu).sub
      continuousOn_const |>.div continuousOn_id (fun t ht => (hpos t ht).ne'))
  have hi₁ : IntervalIntegrable f volume d T := hcont.intervalIntegrable_of_Icc hdT
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => bandPrimitive k B (-log (σ * t ^ θ)))
    (f' := f) (fun t ht => band_primitive_length hi B θ hm
      (hpos t (by rwa [uIcc_of_le hdT] at ht))) hi₁
  rw [band_primitive_zero hs hone (hlu d ⟨hd,le_rfl⟩),sub_zero,
    intervalIntegral.integral_of_le hdT] at he
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hdT).mp hi₁
  rw [← Ioc_union_Ioc_eq_Ioc hd.le hdT,setIntegral_union
    (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi₀ hi',
    setIntegral_eq_zero_of_forall_eq_zero hz,zero_add]
  exact ⟨hi₀.union hi',he⟩

end RemovableSingularityLean.Weights
