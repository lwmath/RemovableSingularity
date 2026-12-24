/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentKernel
public import RemovableSingularityLean.IntrinsicFlux.FluxCellFubini
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith

/-!
# Passing from radial cutoffs to the angular trace

§7. A Lipschitz terminal time allows a measurable
angular derivative in the coefficient. Continuity along the
closed radial segments suffices for the limiting argument.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology IntrinsicFlux
open scoped NNReal

local notation "Q" => ℝ × ℝ
local notation "I" => Icc (-π) π
local notation "Θ" => Ioc (-π) π

private theorem band_moment_angular_integrable {D : Set Q} {l : ℝ} {T : ℝ → ℝ} {W : Q → ℝ}
    (hD : MeasurableSet D)
    (hsec : ∀ θ ∈ Θ, l ≤ T θ ∧ {t | (t,θ) ∈ D} = Ioc l (T θ))
    (hi : IntegrableOn W D) :
    IntegrableOn (fun θ => ∫ t in l..T θ, W (t,θ)) Θ := by
  have hw : Integrable (D.indicator W) (volume.prod volume) := (integrable_indicator_iff hD).mpr hi
  refine hw.integral_prod_right.integrableOn.congr_fun ?_ measurableSet_Ioc
  intro θ hθ
  have hs : MeasurableSet {t | (t,θ) ∈ D} := hD.preimage (measurable_id.prodMk measurable_const)
  have he : (∫ t, D.indicator W (t,θ)) = ∫ t in {t | (t,θ) ∈ D}, W (t,θ) := by
    rw [← integral_indicator hs]
    rfl
  change (∫ t, D.indicator W (t,θ)) = ∫ t in l..T θ, W (t,θ)
  rw [he,intervalIntegral.integral_of_le (hsec θ hθ).1,(hsec θ hθ).2]

theorem band_moment_angular_limit {D : Set Q} {l : ℝ} {T : ℝ → ℝ} {A : Q → ℝ} {M : ℝ → ℝ}
    (hl : 0 < l) (hD : MeasurableSet D) (hθ : ∀ q ∈ D, q.2 ∈ Θ)
    (hsec : ∀ θ ∈ Θ, 2*l ≤ T θ ∧ {t | (t,θ) ∈ D} = Ioc l (T θ))
    (hA : ∀ θ ∈ Θ, ContinuousOn (fun t => A (t,θ)) (Icc l (T θ)))
    (hM : IntegrableOn M Θ) (hb : ∀ θ ∈ Θ, ∀ t ∈ Icc l (T θ), |A (t,θ)| ≤ M θ) :
    let W := fun n (q : Q) => bandMomentKernel l n (T q.2 - q.1) * A q
    (∀ n, IntegrableOn (W n) D) →
      Tendsto (fun n => ∫ q in D, W n q) atTop (𝓝 (∫ θ in -π..π, A (T θ,θ))) := by
  intro W hi
  have hp := neg_le_self Real.pi_pos.le
  have hs (θ) (h : θ ∈ Θ) : l ≤ T θ ∧ {t | (t,θ) ∈ D} = Ioc l (T θ) :=
    ⟨(le_mul_of_one_le_left hl.le one_le_two).trans (hsec θ h).1,(hsec θ h).2⟩
  let f := fun n θ => ∫ t in l..T θ, W n (t,θ)
  have he (n) : (∫ q in D, W n q) = ∫ θ in Θ, f n θ := by
    rw [flux_cell_fubini hD hp hθ hs (hi n),intervalIntegral.integral_of_le hp]
  simp_rw [he,intervalIntegral.integral_of_le hp]
  refine tendsto_integral_of_dominated_convergence M
    (fun n => (band_moment_angular_integrable hD hs (hi n)).1) hM ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ h
    obtain ⟨hc,hn,_,he⟩ := band_moment_kernel hl (hsec θ h).1 n
    let k := fun t => bandMomentKernel l n (T θ-t)
    have hk : ContinuousOn k (Icc l (T θ)) :=
      (hc.comp (continuous_const.sub continuous_id)).continuousOn
    have hu := (hs θ h).1
    rw [Real.norm_eq_abs]
    refine (intervalIntegral.abs_integral_le_integral_abs hu).trans ?_
    have hi₀ : IntervalIntegrable (fun t => k t * M θ) volume l (T θ) :=
      (hk.mul continuousOn_const).intervalIntegrable_of_Icc hu
    have hi₁ : IntervalIntegrable (fun t => |k t * A (t,θ)|) volume l (T θ) :=
      (hk.mul (hA θ h)).abs.intervalIntegrable_of_Icc hu
    refine (intervalIntegral.integral_mono_on hu hi₁ hi₀ ?_).trans_eq ?_
    · intro t ht
      rw [abs_mul,abs_of_nonneg (show 0 ≤ k t from hn _)]
      exact mul_le_mul_of_nonneg_left (hb θ h t ht) (hn _)
    rw [intervalIntegral.integral_mul_const,show (∫ t in l..T θ, k t) = 1 from he,one_mul]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ h
  exact band_moment_kernel_limit hl (hsec θ h).1 (hA θ h)

end RemovableSingularityLean.Weights
