/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPrimitiveIntegral
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Differentiating a cumulative integral with a moving endpoint

§6. Both the fixed mass on a gap and its endpoint
can depend on the center. Work with the derivatives of their
logarithms. The endpoint remains positive locally.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology ContDiff Interval

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
  {k : ℝ → ℝ} {B θ : ℝ}

@[expose] noncomputable def bandMoving (k : ℝ → ℝ) (θ σ t : ℝ) : ℝ :=
  ∫ r in Ioc 0 t, θ * ((cumulative k (-log (σ * r ^ θ)) - 1) / r)

theorem band_moving_deriv (hi : Integrable k) (hs : Function.support k ⊆ Iic B)
    (hone : ∫ v, k v = 1) (hθ : 0 < θ)
    {σ t : X → ℝ} {A D : X →L[ℝ] ℝ}
    (hm : ∀ᶠ z in 𝓝 x, 0 < σ z) (ht : ∀ᶠ z in 𝓝 x, 0 < t z)
    (ha : HasFDerivAt (fun z => log (σ z)) A x) (hd : HasFDerivAt (fun z => log (t z)) D x) :
    HasFDerivAt (fun z => bandMoving k θ (σ z) (t z))
      ((cumulative k (-log (σ x * t x ^ θ)) - 1) • (A + θ • D)) x := by
  have he := (ha.add (hd.const_mul θ)).neg
  have hh := (band_primitive_deriv hi B (-(log (σ x) + θ * log (t x)))).comp_hasFDerivAt x he
  rw [log_mul hm.self_of_nhds.ne' (rpow_pos_of_pos ht.self_of_nhds _).ne',
    log_rpow ht.self_of_nhds]
  rw [smul_neg,← neg_smul,neg_sub] at hh
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [hm,ht] with z hz hz'
  unfold bandMoving
  rw [(band_primitive_integral hi hs hone hθ hz hz').2,log_mul hz.ne'
    (rpow_pos_of_pos hz' _).ne',log_rpow hz']
  rfl

theorem band_fixed_deriv (hi : Integrable k) (hs : Function.support k ⊆ Iic B)
    (hone : ∫ v, k v = 1) (hθ : 0 < θ)
    {σ : X → ℝ} {A : X →L[ℝ] ℝ} {T : ℝ}
    (hm : ∀ᶠ z in 𝓝 x, 0 < σ z) (hT : 0 < T)
    (ha : HasFDerivAt (fun z => log (σ z)) A x) :
    HasFDerivAt (fun z => bandMoving k θ (σ z) T)
      ((cumulative k (-log (σ x * T ^ θ)) - 1) • A) x := by
  simpa only [smul_zero,add_zero] using band_moving_deriv hi hs hone hθ hm
    (Eventually.of_forall fun _ => hT) ha (hasFDerivAt_const (log T) x)

end RemovableSingularityLean.Weights
