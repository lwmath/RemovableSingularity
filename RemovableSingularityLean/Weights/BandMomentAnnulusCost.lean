/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentAnnulusGradient
public import RemovableSingularityLean.Weights.BandMomentAnnulusTest
import Mathlib.Tactic.Linarith

/-!
# Annular cutoffs with the radial area factor

§7. Return the squared derivatives of
the rescaled tests to the band before summing over the annuli.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set Filter Metric MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Topology

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

theorem band_moment_annulus_cost :
    ∃ B : ℝ, 0 < B ∧ ∀ {S : Set E3}, embedded_surface S → proper_in S P₀ →
    ∀ {M H : ℝ} {j : ℕ} {δ : ℕ → ℝ}, 0 < j → 400*j+8 ≤ M → 2 ≤ H →
    let U := countCore S M δ j
    let d := relativeCurvatureRadius S
    let E := {z ∈ U | M/4 ≤ |logRadius z - M|}
    let F := {z ∈ U | d z ≤ H*bandCutoff (δ j*M)}
    let R := fun n => min 1 (16 * growthRadius n)
    let V := fun n => {y : E3 | R n • y ∈ S} ∩ {y | 1/64 < ‖y‖ ∧ ‖y‖ < 1/4}
    let a := fun n (x : E3) => (R n)⁻¹ • x
    ∃ (N : ℕ) (χ : E3 → ℝ) (c : ℕ → E3 → ℝ),
      let u := fun n x => (V n).indicator (c n) (a n x)
      let e := fun n x => (‖x‖/R n) * (V n).indicator
        (fun y => ‖gapBaseGradient (V n) (c n) y‖) (a n x)
      LocallyLipschitzOn S χ ∧ (∀ x ∈ S, χ x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ countInterior S M δ j, χ x = 1) ∧
      (∀ x ∈ S, x ∉ U → χ =ᶠ[𝓝[S] x] fun _ => 0) ∧
      (∀ n, 0 < R n ∧ R n ≤ 1 ∧ embedded_surface (V n) ∧ LocallyLipschitzOn (V n) (c n) ∧
        ∀ y ∈ V n, (R n • y ∉ U ∨ ‖y‖ < 1/32 ∨ 1/8 < ‖y‖) →
          c n =ᶠ[𝓝[V n] y] fun _ => 0) ∧
      (∀ x ∈ U, χ x^2 = ∑ n ∈ Finset.range N, u n x^2) ∧
      ∀ᵐ x ∂radialMeasure.restrict U,
        (∑ n ∈ Finset.range N, e n x^2) ≤
          B*χ x^2 + B*(E.indicator (fun _ => 1) x + F.indicator (fun y => d y^(-2:ℝ)) x) := by
  obtain ⟨B,hB,h⟩ := band_moment_cut_family
  refine ⟨B,hB,?_⟩
  intro S hs hp M H j δ hj hM hH U d E F R V a
  obtain ⟨N,χ,v,hχ,hv,hb,hi,hz,hz',hpart,ha⟩ := h (δ := δ) hs hp hj hM hH
  let c := fun n (y : E3) => v n (R n • y)
  have ht (n) := band_moment_annulus_test hs hj hM n (hv n) (hz' n)
  refine ⟨N,χ,c,?_⟩
  intro u e
  refine ⟨hχ,hb,hi,hz,fun n => ⟨(ht n).1,(ht n).2.1,(ht n).2.2.1,
    (ht n).2.2.2.1,(ht n).2.2.2.2.1⟩,?_,?_⟩
  · intro x hx
    rw [hpart x hx]
    exact Finset.sum_congr rfl fun n _ => congrArg (· ^ 2) ((ht n).2.2.2.2.2 x hx).symm
  filter_upwards [ha] with x hx
  refine le_trans (Finset.sum_le_sum fun n _ => ?_) hx.2
  obtain ⟨hR,_,hV,_⟩ := ht n
  by_cases hy : a n x ∈ V n
  · have hi' : R n • a n x = x := smul_inv_smul₀ hR.ne' x
    have hg : ∀ᶠ z in 𝓝[S] (R n • a n x), (R n)⁻¹ • z ∈ V n := by
      have ho : IsOpen {y : E3 | 1/64 < ‖y‖ ∧ ‖y‖ < 1/4} :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      rw [hi']
      have hc : ContinuousWithinAt (a n) S x := (continuous_id.const_smul (R n)⁻¹).continuousWithinAt
      filter_upwards [self_mem_nhdsWithin,hc.eventually (ho.mem_nhds hy.2)] with z hz hz'
      exact ⟨by change R n • (R n)⁻¹ • z ∈ S; rwa [smul_inv_smul₀ hR.ne'],hz'⟩
    have he := (band_moment_annulus_gradient hs hV hR hy
      (lt_trans (by norm_num) hy.2.1) (fun _ h => h.1) hg).2 (v n) (by rw [hi']; exact hx.1 n)
    rw [hi'] at he
    change gapBaseGradient (V n) (c n) (a n x) = _ at he
    unfold e
    rw [indicator_of_mem hy,he,norm_smul,norm_smul,Real.norm_of_nonneg hR.le,
      Real.norm_of_nonneg (norm_nonneg _),← mul_assoc,div_mul_cancel₀ _ hR.ne']
  unfold e
  rw [indicator_of_notMem hy,mul_zero,zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

end RemovableSingularityLean.Weights
