/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentAngularLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# The radial and angular columns at a moving boundary

§7. The derivative of the angular cutoff contributes
the same radial kernel multiplied by the derivative of the terminal
time. The two coefficients are bounded on a compact strip.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology
open scoped NNReal

local notation "Q" => ℝ × ℝ
local notation "I" => Icc (-π) π
local notation "Θ" => Ioc (-π) π

theorem band_moment_angular_pair {D : Set Q} {l b : ℝ} {T : ℝ → ℝ} {A B : Q → ℝ}
    {L : ℝ≥0} (hl : 0 < l) (hD : MeasurableSet D) (hθ : ∀ q ∈ D, q.2 ∈ Θ)
    (ht : LipschitzOnWith L T I) (hm : ∀ θ ∈ I, 2*l ≤ T θ ∧ T θ ≤ b)
    (hsec : ∀ θ ∈ Θ, {t | (t,θ) ∈ D} = Ioc l (T θ))
    (hA : ContinuousOn A (Icc l b ×ˢ I)) (hB : ContinuousOn B (Icc l b ×ˢ I)) :
    let U := fun q : Q => A q + B q * deriv T q.2
    let W := fun n (q : Q) => bandMomentKernel l n (T q.2 - q.1) * U q
    (∀ n, IntegrableOn (W n) D) ∧
      Tendsto (fun n => ∫ q in D, W n q) atTop (𝓝 (∫ θ in -π..π, U (T θ,θ))) := by
  intro U W
  let K := Icc l b ×ˢ I
  have hc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hp := neg_le_self Real.pi_pos.le
  have ha : AbsolutelyContinuousOnInterval T (-π) π :=
    (show LipschitzOnWith L T (uIcc (-π) π) by rwa [uIcc_of_le hp]).absolutelyContinuousOnInterval
  have hd : IntegrableOn (deriv T) I :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hp).mp ha.intervalIntegrable_deriv
  have hmap (θ) (h : θ ∈ Θ) : MapsTo (fun t => (t,θ)) (Icc l (T θ)) K :=
    fun _ hu => ⟨⟨hu.1,hu.2.trans (hm θ (Ioc_subset_Icc_self h)).2⟩,Ioc_subset_Icc_self h⟩
  have hsub : D ⊆ K := by
    intro q hq
    have hu : q.1 ∈ Ioc l (T q.2) := by rw [← hsec _ (hθ q hq)]; exact hq
    exact hmap _ (hθ q hq) (Ioc_subset_Icc_self hu)
  obtain ⟨X,hX⟩ := hc.exists_bound_of_continuousOn hA
  obtain ⟨Y,hY⟩ := hc.exists_bound_of_continuousOn hB
  have hi : IntegrableOn U K := by
    have hj : IntegrableOn (fun q : Q => deriv T q.2) K := by
      unfold IntegrableOn K
      rw [Measure.volume_eq_prod,← Measure.prod_restrict]
      exact hd.comp_snd _
    exact (hA.integrableOn_compact hc).add
      (hj.bdd_mul (hB.aestronglyMeasurable hc.measurableSet)
        ((ae_restrict_mem hc.measurableSet).mono fun _ h => hY _ h))
  have hi' (n) : IntegrableOn (W n) D := by
    have ht' : ContinuousOn (fun q : Q => T q.2 - q.1) K :=
      (ht.continuousOn.comp (show ContinuousOn Prod.snd K from continuousOn_snd) (fun _ h => h.2)).sub continuousOn_fst
    have hk : Continuous (bandMomentKernel l n) :=
      (band_moment_kernel hl (T := 2*l) le_rfl n).1
    have hf := hk.comp_continuousOn ht'
    obtain ⟨Z,hZ⟩ := hc.exists_bound_of_continuousOn hf
    exact IntegrableOn.mono_set (hi.bdd_mul (hf.aestronglyMeasurable hc.measurableSet)
      ((ae_restrict_mem hc.measurableSet).mono fun _ h => hZ _ h)) hsub
  let M := fun θ => X + Y * |deriv T θ|
  have hM : IntegrableOn M Θ :=
    (integrableOn_const (s := Θ) (C := X) (by simp)).add
      ((hd.mono_set Ioc_subset_Icc_self).abs.const_mul Y)
  refine ⟨hi',band_moment_angular_limit hl hD hθ
    (fun θ h => ⟨(hm θ (Ioc_subset_Icc_self h)).1,hsec θ h⟩) ?_ hM ?_ hi'⟩
  · intro θ h
    have hφ : Continuous (fun t : ℝ => (t,θ)) := continuous_id.prodMk continuous_const
    exact (hA.comp hφ.continuousOn (hmap θ h)).add
      ((hB.comp hφ.continuousOn (hmap θ h)).mul (continuousOn_const (c := deriv T θ)))
  intro θ h t hu
  have hv := hmap θ h hu
  unfold U M
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Real.norm_eq_abs _).symm.trans_le (hX _ hv)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm.trans_le (hY _ hv)) (abs_nonneg _)

end RemovableSingularityLean.Weights
