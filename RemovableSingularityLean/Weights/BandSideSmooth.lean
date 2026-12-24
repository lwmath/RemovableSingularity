/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.Weights.BandEntryDerivative
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.NormNum

/-!
# Joint regularity of the jump in the oriented bias variable

The bias stays away from one on the full integration interval.
On a common neighborhood the height is nonzero and both masses
are positive, so each cumulative term is continuously differentiable.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set OrderedLine
open scoped Topology

theorem band_side_smooth {k : ℝ → ℝ} (hk : ContDiff ℝ 1 (cumulative k))
    {a m σ : E3 → ℝ} {x : E3} (ha : ContDiffAt ℝ 1 a x) (hm : ContDiffAt ℝ 1 m x)
    (hs : ContDiffAt ℝ 1 σ x) (hne : a x ≠ 0) (hp : 0 < m x) (hp' : 0 < σ x) (θ : ℝ) :
    let f := fun (z : E3) (v : ℝ) => bandJump k θ (σ z) (m z) (|a z| / (1-v))
    ∃ U ∈ 𝓝 x, IsOpen U ∧ ContDiffOn ℝ 1 (Function.uncurry f) (U ×ˢ Icc (1/4:ℝ) (3/4)) := by
  intro f
  have he : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 1 a z ∧ ContDiffAt ℝ 1 m z ∧ ContDiffAt ℝ 1 σ z ∧
      a z ≠ 0 ∧ 0 < m z ∧ 0 < σ z := by
    filter_upwards [ha.eventually (by simp), hm.eventually (by simp), hs.eventually (by simp),
      ha.continuousAt.eventually_ne hne, hm.continuousAt.eventually (lt_mem_nhds hp),
      hs.continuousAt.eventually (lt_mem_nhds hp')] with z hz hz' hz'' h₁ h₂ h₃
    exact ⟨hz, hz', hz'', h₁, h₂, h₃⟩
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp he
  refine ⟨U, ho.mem_nhds hx, ho, ?_⟩
  intro q hq
  obtain ⟨ha', hm', hs', hne', h₁, h₂⟩ := hU hq.1
  have hd : 0 < 1 - q.2 := sub_pos.mpr (hq.2.2.trans_lt (by norm_num))
  have ht := div_pos (abs_pos.mpr hne') hd
  have hd' : ContDiffAt ℝ 1 (fun z : E3 × ℝ => 1 - z.2) q := contDiffAt_const.sub contDiffAt_snd
  have ht' := ((ha'.abs hne').comp q contDiffAt_fst).div hd' hd.ne'
  have hr := ht'.rpow_const_of_ne (p := θ) ht.ne'
  have hr' := rpow_pos_of_pos ht θ
  have hσ := hs'.comp q contDiffAt_fst
  have hσm := hσ.add (hm'.comp q contDiffAt_fst)
  have hl := ((hσ.mul hr).log (mul_pos h₂ hr').ne').neg
  have hu := ((hσm.mul hr).log (mul_pos (add_pos h₂ h₁) hr').ne').neg
  exact ((hk.contDiffAt.comp q hl).sub (hk.contDiffAt.comp q hu)).contDiffWithinAt

end RemovableSingularityLean.Weights
