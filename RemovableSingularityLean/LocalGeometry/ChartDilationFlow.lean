/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.LocalGeometry.ChartDilation
import RemovableSingularityLean.LocalGeometry.ChartFlow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Stationarity and stability under Euclidean rescaling

§2. Conjugate the flow by the affine dilation and
divide the energy of every deformed image by the same positive area factor.
The time interval is unchanged. Both derivatives are divided by the same
positive factor, preserving vanishing of the first and the sign of the second.
-/

public section

open Set
open scoped ContDiff Manifold

namespace RemovableSingularityLean.LocalGeometry

local notation "I₃" => 𝓘(ℝ, E3)

variable {x₀ : E3} {t : ℝ} {S V : Set E3} {G : E3 → E3 → ℝ}

private theorem variation_test_dilation {test : (ℝ → ℝ) → Prop} (ht : 0 < t)
    (h : variation_test G ((fun y : E3 => x₀ + t • y) '' S)
      ((fun y : E3 => x₀ + t • y) '' V) test)
    (hdiv : ∀ a, test a → test (fun r => a r / t ^ 2)) :
    variation_test (fun y v => G (x₀ + t • y) v) S V test := by
  let A : E3 ≃ₜ E3 := (Homeomorph.smulOfNeZero t ht.ne').trans (Homeomorph.addLeft x₀)
  let e := A.symm.toOpenPartialHomeomorph
  have he : e ∈ IsManifold.maximalAtlas I₃ ∞ E3 := by
    have hc : ContDiff ℝ ∞ A := contDiff_const.add (contDiff_id.const_smul t)
    have hc' : ContDiff ℝ ∞ A.symm :=
      ((contDiff_const (c := -x₀)).add contDiff_id).const_smul t⁻¹
    exact e.mem_maximalAtlas_of_contMDiffOn hc'.contMDiff.contMDiffOn hc.contMDiff.contMDiffOn
  intro Y hY W ho hc hw hs
  obtain ⟨X, hX, hsX, hXY⟩ :=
    exists_chart_variation_field he hY hc (subset_univ _) hs
  have hc' : IsCompact (closure (A '' W)) := by
    rw [← A.image_closure]
    exact hc.image A.continuous
  have hw' : closure (A '' W) ⊆ A '' V := by
    rw [← A.image_closure]
    exact Set.image_mono hw
  obtain ⟨ε, Φ, a, hε, h0, hf, ha, ht'⟩ := h X hX (A '' W)
    (A.isOpenMap W ho) hc' hw' hsX
  obtain ⟨Ψ, h0', hf', him⟩ :=
    exists_chart_variation_flow he hX (subset_univ _) (subset_univ _) hXY h0 hf
  refine ⟨ε, Ψ, fun r => a r / t ^ 2, hε, h0', hf', ?_, hdiv a ht'⟩
  intro r hr
  have him' := him r hr (A '' S)
  change Ψ r '' (A.symm '' ((A '' S) ∩ univ)) =
    A.symm '' ((Φ r '' (A '' S)) ∩ univ) at him'
  have hl : Function.LeftInverse A.symm A := A.symm_apply_apply
  have hr' : Function.LeftInverse A A.symm := A.apply_symm_apply
  rw [inter_univ, inter_univ, hl.image_image] at him'
  apply has_energy_chart_dilation ht
  change has_energy G (A '' (Ψ r '' S)) (A '' W) (a r)
  rw [him', hr'.image_image]
  exact ha r hr

/-- Dilation takes a stationary surface to a stationary surface for the
rescaled integrand, on the whole rescaled set. -/
theorem stationary_chart_dilation (ht : 0 < t)
    (h : stationary G ((fun y : E3 => x₀ + t • y) '' S)
      ((fun y : E3 => x₀ + t • y) '' V)) :
    stationary (fun y v => G (x₀ + t • y) v) S V := by
  refine variation_test_dilation ht h ?_
  intro a ha
  simpa only [zero_div] using ha.div_const (t ^ 2)

/-- Stability is preserved on the same rescaled set. -/
theorem stable_chart_dilation (ht : 0 < t)
    (h : stable G ((fun y : E3 => x₀ + t • y) '' S)
      ((fun y : E3 => x₀ + t • y) '' V)) :
    stable (fun y v => G (x₀ + t • y) v) S V := by
  refine variation_test_dilation ht h ?_
  rintro a ⟨d, b, hb, hd, hb'⟩
  exact ⟨fun r => d r / t ^ 2, b / t ^ 2, div_nonneg hb (sq_nonneg _),
    hd.mono fun _ hr => hr.div_const _, hb'.div_const _⟩

end RemovableSingularityLean.LocalGeometry
