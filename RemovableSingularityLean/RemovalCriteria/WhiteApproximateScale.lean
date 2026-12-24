/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteSecondTest
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import RemovableSingularityLean.LocalGeometry.ChartDilation
import RemovableSingularityLean.LocalGeometry.ChartFlow
import RemovableSingularityLean.RemovalCriteria.WhiteChartFlow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Rescaling approximation of test fields near the puncture

§1 and §2 and §3. Conjugate both flows by the same affine
dilation. Their energies and both time derivatives acquire the same
area factor. The allowed region of change is dilated with the test.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Set Bundle LocalGeometry
open scoped Bundle ContDiff Manifold

local notation "I₃" => 𝓘(ℝ, E3)

private theorem white_second_test_scale {x₀ : E3} {t a : ℝ} {S W : Set E3}
    {G : E3 → E3 → ℝ} {X Y : (x : E3) → TangentSpace I₃ x}
    {A : E3 ≃ₜ E3} (ht : 0 < t) (hA : (A : E3 → E3) = fun y => x₀ + t • y)
    (he : A.symm.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas I₃ ∞ E3)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hXY : ∀ x ∈ A.symm.toOpenPartialHomeomorph.source,
      mfderiv I₃ I₃ A.symm x (X x) = Y (A.symm x))
    (h : whiteSecondTest (N := E3) G (A '' S) (A '' W) X a) :
    whiteSecondTest (N := E3) (fun y v => G (x₀ + t • y) v) S W Y (a / t ^ 2) := by
  obtain ⟨δ, Φ, E, d, hδ, h₀, hf, hE, hd, ha⟩ := h
  obtain ⟨Ψ, h₀', hf', him⟩ :=
    exists_chart_variation_flow he hX (subset_univ _) (subset_univ _) hXY h₀ hf
  refine ⟨δ, Ψ, fun r => E r / t ^ 2, fun r => d r / t ^ 2, hδ, h₀', hf', ?_,
    hd.mono (fun _ hr => hr.div_const _), ha.div_const _⟩
  intro r hr
  have him' := him r hr (A '' S)
  change Ψ r '' (A.symm '' ((A '' S) ∩ univ)) =
    A.symm '' ((Φ r '' (A '' S)) ∩ univ) at him'
  have hl : Function.LeftInverse A.symm A := A.symm_apply_apply
  have hr' : Function.LeftInverse A A.symm := A.apply_symm_apply
  rw [inter_univ, inter_univ, hl.image_image] at him'
  apply has_energy_chart_dilation ht
  rw [← hA, him', hr'.image_image]
  exact hE r hr

/-- A positive dilation preserves the approximation property, with the original error
budget multiplied by the area factor before passing to the smaller coordinates. -/
theorem white_approximate_scale {x₀ p : E3} {t : ℝ} {S V : Set E3} {G : E3 → E3 → ℝ}
    (ht : 0 < t)
    (h : whiteApproximation (N := E3) G ((fun y => x₀ + t • y) '' S)
      ((fun y => x₀ + t • y) '' V) (x₀ + t • p)) :
    whiteApproximation (N := E3) (fun y v => G (x₀ + t • y) v) S V p := by
  let A : E3 ≃ₜ E3 := (Homeomorph.smulOfNeZero t ht.ne').trans (Homeomorph.addLeft x₀)
  let e := A.symm.toOpenPartialHomeomorph
  have he : e ∈ IsManifold.maximalAtlas I₃ ∞ E3 := by
    have hc : ContDiff ℝ ∞ A := contDiff_const.add (contDiff_id.const_smul t)
    have hc' : ContDiff ℝ ∞ A.symm :=
      ((contDiff_const (c := -x₀)).add contDiff_id).const_smul t⁻¹
    exact e.mem_maximalAtlas_of_contMDiffOn hc'.contMDiff.contMDiffOn hc.contMDiff.contMDiffOn
  intro P hP W ho hc hw hs D hD ε hε
  obtain ⟨X, hX, hsX, hXP⟩ := exists_chart_variation_field he hP hc (subset_univ _) hs
  have hc' : IsCompact (closure (A '' W)) := by
    rw [← A.image_closure]
    exact hc.image A.continuous
  have hw' : closure (A '' W) ⊆ A '' V := by
    rw [← A.image_closure]
    exact image_mono hw
  change whiteApproximation (N := E3) G (A '' S) (A '' V) (A p) at h
  obtain ⟨Z, a, b, hZ, hsZ, hZ₀, hZX, ha, hb, hlt⟩ :=
    h X hX (A '' W) (A.isOpenMap W ho) hc' hw' hsX (A '' D)
      (A.isOpenMap.image_mem_nhds hD) (ε * t ^ 2) (mul_pos hε (pow_pos ht 2))
  obtain ⟨Q, hQ, hsQ, hQZ⟩ := white_chart_field he hZ hc' (subset_univ _) hsZ
  have hd : e.MDifferentiable I₃ I₃ :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have hZQ (x) (hx : x ∈ e.source) : mfderiv I₃ I₃ e x (Z x) = Q (e x) := by
    apply hd.symm.mfderiv_injective (e.map_source hx)
    rw [hQZ _ (e.map_source hx), e.left_inv hx]
    exact (hd.mfderiv hx).symm_apply_apply _
  have hA : (A : E3 → E3) = fun y => x₀ + t • y := rfl
  refine ⟨Q, a / t ^ 2, b / t ^ 2, hQ, ?_, ?_, ?_,
    white_second_test_scale ht hA he hX hXP ha,
    white_second_test_scale ht hA he hZ hZQ hb, ?_⟩
  · have hl : Function.LeftInverse A.symm A := A.symm_apply_apply
    change closure {x | Q x ≠ 0} ⊆ A.symm '' (A '' W) at hsQ
    rwa [hl.image_image] at hsQ
  · filter_upwards [A.continuous.continuousAt.eventually hZ₀] with y hy
    have hz := hZQ (A y) (mem_univ _)
    change _ = Q (A.symm (A y)) at hz
    rw [A.symm_apply_apply, hy, map_zero] at hz
    exact hz.symm
  · intro y hy
    have hz := hZQ (A y) (mem_univ _)
    have hx := hXP (A y) (mem_univ _)
    change _ = Q (A.symm (A y)) at hz
    change _ = P (A.symm (A y)) at hx
    rw [A.symm_apply_apply, hZX _ (fun h => hy (A.injective.mem_set_image.mp h))] at hz
    rw [A.symm_apply_apply] at hx
    exact hz.symm.trans hx
  · rw [div_lt_iff₀ (pow_pos ht 2), add_mul, div_mul_cancel₀ _ (pow_pos ht 2).ne']
    exact hlt

end RemovableSingularityLean.RemovalCriteria
