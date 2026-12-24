/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMoving
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Module

/-!
# Differentiating from an entry to the fixed upper endpoint

§6. The mass derivative integrates the kernel on the whole
remaining interval. The length derivative only sees the moving
lower endpoint. The terminal cumulative value is retained.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
  {k : ℝ → ℝ} {B θ : ℝ}

@[expose] noncomputable def bandMovingTail (k : ℝ → ℝ) (θ σ t T : ℝ) : ℝ :=
  ∫ r in Ioc t T, θ * ((cumulative k (-log (σ * r ^ θ)) - 1) / r)

@[expose] noncomputable def bandKernelTail (k : ℝ → ℝ) (θ σ t T : ℝ) : ℝ :=
  ∫ r in Ioc t T, k (-log (σ * r ^ θ)) * (θ / r)

theorem band_moving_tail_eq (hi : Integrable k) (hs : Function.support k ⊆ Iic B)
    (hone : ∫ v, k v = 1) (hθ : 0 < θ) {σ t T : ℝ}
    (hm : 0 < σ) (ht : 0 < t) (ht' : t ≤ T) :
    bandMovingTail k θ σ t T = bandMoving k θ σ T - bandMoving k θ σ t := by
  have hh := (band_primitive_integral hi hs hone hθ hm (ht.trans_le ht')).1
  unfold bandMovingTail bandMoving
  rw [← setIntegral_sdiff measurableSet_Ioc hh (Ioc_subset_Ioc_right ht'),
    show Ioc 0 T \ Ioc 0 t = Ioc t T from by
      ext r
      exact ⟨fun h => ⟨lt_of_not_ge (fun h' => h.2 ⟨h.1.1,h'⟩),h.1.2⟩,
        fun h => ⟨⟨ht.trans h.1,h.2⟩,fun h' => h.1.not_ge h'.2⟩⟩]

theorem band_moving_tail_deriv (hk : Continuous k) (hi : Integrable k)
    (hs : Function.support k ⊆ Iic B) (hone : ∫ v, k v = 1) (hθ : 0 < θ)
    {σ t : X → ℝ} {A D : X →L[ℝ] ℝ} {T : ℝ}
    (hm : ∀ᶠ z in 𝓝 x, 0 < σ z) (ht : ∀ᶠ z in 𝓝 x, t z ∈ Ioc 0 T)
    (ha : HasFDerivAt (fun z => log (σ z)) A x) (hd : HasFDerivAt (fun z => log (t z)) D x) :
    HasFDerivAt (fun z => bandMovingTail k θ (σ z) (t z) T)
      (-(bandKernelTail k θ (σ x) (t x) T • A) +
        θ • ((1 - cumulative k (-log (σ x * t x ^ θ))) • D)) x := by
  obtain ⟨htx,htx'⟩ := ht.self_of_nhds
  have h₁ := band_fixed_deriv hi hs hone hθ hm (htx.trans_le htx') ha
  have h₂ := band_moving_deriv hi hs hone hθ hm (ht.mono fun _ hz => hz.1) ha hd
  refine HasFDerivAt.congr_of_eventuallyEq (f := fun z =>
    bandMoving k θ (σ z) T - bandMoving k θ (σ z) (t z)) ?_ ?_
  · rw [bandKernelTail,integral_fixed_mass hk hi hm.self_of_nhds htx htx']
    convert h₁.sub h₂ using 1
    module
  filter_upwards [hm,ht] with z hz hz'
  exact band_moving_tail_eq hi hs hone hθ hz hz'.1 hz'.2

end RemovableSingularityLean.Weights
