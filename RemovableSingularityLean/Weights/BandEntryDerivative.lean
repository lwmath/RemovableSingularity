/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMovingTail
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Module

/-!
# The boundary term of one moving entry

§6. Subtract the tail with the old mass
from the tail including the new atom. This yields the two interior
terms and the positive jump times the logarithmic entry derivative.
The jump equals the integral obtained by adding the atom continuously.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
  {k : ℝ → ℝ} {B θ : ℝ}

@[expose] noncomputable def bandJump (k : ℝ → ℝ) (θ σ m t : ℝ) : ℝ :=
  cumulative k (-log (σ * t ^ θ)) - cumulative k (-log ((σ+m) * t ^ θ))

theorem band_jump_integral (hk : Continuous k) (hi : Integrable k)
    {σ m t : ℝ} (hm : 0 < σ) (hm' : 0 ≤ m) (ht : 0 < t) (θ : ℝ) :
    bandJump k θ σ m t =
      ∫ q in Ioc 0 m, k (-log ((σ + q) * t ^ θ)) / (σ + q) :=
  (integral_add_mass hk hi hm (rpow_pos_of_pos ht _) hm').symm

@[expose] noncomputable def bandEntry (k : ℝ → ℝ) (θ σ m t T : ℝ) : ℝ :=
  bandMovingTail k θ (σ+m) t T - bandMovingTail k θ σ t T

theorem band_entry_deriv (hk : Continuous k) (hi : Integrable k)
    (hs : Function.support k ⊆ Iic B) (hone : ∫ v, k v = 1) (hθ : 0 < θ)
    {σ m t : X → ℝ} {A A' D : X →L[ℝ] ℝ} {T : ℝ}
    (hm : ∀ᶠ z in 𝓝 x, 0 < σ z) (hm' : ∀ᶠ z in 𝓝 x, 0 < m z)
    (ht : ∀ᶠ z in 𝓝 x, t z ∈ Ioc 0 T)
    (ha : HasFDerivAt (fun z => log (σ z)) A x)
    (ha' : HasFDerivAt (fun z => log (σ z + m z)) A' x)
    (hd : HasFDerivAt (fun z => log (t z)) D x) :
    HasFDerivAt (fun z => bandEntry k θ (σ z) (m z) (t z) T)
      (-(bandKernelTail k θ (σ x + m x) (t x) T • A' -
        bandKernelTail k θ (σ x) (t x) T • A) +
        θ • (bandJump k θ (σ x) (m x) (t x) • D)) x := by
  have ha₀ : ∀ᶠ z in 𝓝 x, 0 < σ z + m z :=
    (hm.and hm').mono fun _ hz => add_pos hz.1 hz.2
  have h₁ := band_moving_tail_deriv hk hi hs hone hθ hm ht ha hd
  have h₂ := band_moving_tail_deriv hk hi hs hone hθ (σ := fun z => σ z + m z) ha₀ ht ha' hd
  unfold bandEntry bandJump
  convert h₂.sub h₁ using 1
  module

end RemovableSingularityLean.Weights
