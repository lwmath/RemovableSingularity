/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Joint regularity of the fractional mass density

The preceding mass stays positive on one neighborhood of the base
point. This keeps the interpolated mass positive for every fraction
in the closed unit interval, including zero.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology

theorem band_fraction_smooth {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k)
    {σ m t : E3 → ℝ} {x : E3} (hσ : ContDiffAt ℝ 1 σ x)
    (hm : ContDiffAt ℝ 1 m x) (ht : ContDiffAt ℝ 1 t x)
    (hs : 0 < σ x) (hp : 0 < m x) (htp : 0 < t x) (θ : ℝ) :
    let f := fun (z : E3) (r : ℝ) =>
      k (-log ((σ z + r * m z) * t z ^ θ)) * (m z / (σ z + r * m z))
    ∃ U ∈ 𝓝 x, IsOpen U ∧ ContDiffOn ℝ 1 (Function.uncurry f) (U ×ˢ Icc (0:ℝ) 1) := by
  intro f
  have he : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 1 σ z ∧ ContDiffAt ℝ 1 m z ∧ ContDiffAt ℝ 1 t z ∧
      0 < σ z ∧ 0 < m z ∧ 0 < t z := by
    filter_upwards [hσ.eventually (by simp), hm.eventually (by simp), ht.eventually (by simp),
      hσ.continuousAt.eventually (lt_mem_nhds hs), hm.continuousAt.eventually (lt_mem_nhds hp),
      ht.continuousAt.eventually (lt_mem_nhds htp)] with z hz hz' hz'' h₁ h₂ h₃
    exact ⟨hz, hz', hz'', h₁, h₂, h₃⟩
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp he
  refine ⟨U, ho.mem_nhds hx, ho, ?_⟩
  intro q hq
  obtain ⟨hσ', hm', ht', hs', hp', htp'⟩ := hU hq.1
  have hden : 0 < σ q.1 + q.2 * m q.1 :=
    add_pos_of_pos_of_nonneg hs' (mul_nonneg hq.2.1 hp'.le)
  have hc := hm'.comp q contDiffAt_fst
  have hd := (hσ'.comp q contDiffAt_fst).add (contDiffAt_snd.mul hc)
  have hr := (ht'.comp q contDiffAt_fst).rpow_const_of_ne (p := θ) htp'.ne'
  have hl := ((hd.mul hr).log (mul_pos hden (rpow_pos_of_pos htp' θ)).ne').neg
  exact ((hk.contDiffAt.comp q hl).mul (hc.div hd hden.ne')).contDiffWithinAt

end RemovableSingularityLean.Weights
