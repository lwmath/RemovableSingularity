/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentDerivative
import RemovableSingularityLean.Weights.BandMomentRay
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.Weights.BandPullback
import RemovableSingularityLean.Weights.BandRetract
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-!
# The volume identity for the actual cell test

§7. In the zero set use that the corrected test has a
minimum. This avoids any regularity assumption on the adjusted radius
at a zero of the cutoff. The integration by parts input still concerns
the actual discontinuous test and the divergence of the physical flux.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Filter MeasureTheory LocalGeometry OneSidedCurvature IntrinsicFlux
open scoped RealInnerProductSpace ContDiff Topology

local notation "μ" => surfaceMeasure E3

theorem band_moment_zero_gradient {S : Set E3} {g : E3 → ℝ} {x : E3}
    (hs : embedded_surface S) (hx : x ∈ S) (hx' : 0 < ‖x‖)
    (hg : ∀ y ∈ S, 0 ≤ g y) (hz : g x = 0) : gapBaseGradient S g x = 0 := by
  by_cases hd : DifferentiableWithinAt ℝ g S x
  · obtain ⟨p,hpx,_,hm,_,hdp⟩ := band_retract hs hx hx'
    have hm' : IsLocalMin (fun y => g (p y)) x := by
      filter_upwards [hm] with y hy
      change g (p x) ≤ g (p y)
      rw [hpx,hz]
      exact hg _ hy
    have hh := band_pullback_proj hs hdp.differentiableAt hm (f := g)
      (by rwa [hpx]) (by rw [hpx,hdp.fderiv])
    rw [hpx] at hh
    have he := hm'.hasFDerivAt_eq_zero hh
    apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    exact DFunLike.congr_fun he (gapBaseGradient S g x)
  simp [gapBaseGradient,gapTangentialGradient,gradientWithin,
    fderivWithin_zero_of_not_differentiableWithinAt hd]

/-- D is the divergence of P Y, q the potential with its coefficient,
and r₁ the first component of the residual. -/
theorem band_moment_cell_identity {S P : Set E3} {F : E3 → E3 → ℝ}
    {χ W : E3 → ℝ} {φ : ℝ → ℝ}
    (hs : embedded_surface S) (hx : ∀ x ∈ S, 0 < ‖x‖)
    (hc : ContDiff ℝ ∞ φ) (η t θ d k : ℝ)
    (hχ : LocallyLipschitzOn S χ) (hw : LocallyLipschitzOn S W)
    (hW : ∀ x ∈ S, χ x ≠ 0 → 0 < W x)
    (Y : E3 → E3) (D A q u r₁ : E3 → ℝ) :
    let s := fluxRadius S P d k
    let r := fluxAdjustedRadius F S P d k
    let ψ := bandPsi φ η t
    let b := bandMomentSlope φ η t
    let ρ := fun x => ψ (r x) / ψ (s x)
    let ν := fun x => gapBaseNormal S x x
    let T := fun x => joP F (x,ν x)
    let G := gapBaseGradient S (fun y => log (r y))
    let Z := fun x => ‖x‖⁻¹ • bandZ S W θ x
    let f := fun x => χ x * √(W x * ψ (s x))
    let H := fun x => (2*√(W x * ψ (s x))) • gapBaseGradient S χ x +
      (θ*f x) • (‖x‖⁻¹ • bandR S x)
    let g := fun x => χ x^2 * W x * ψ (r x)
    let U₁ := fun x => ρ x*(f x^2*A x + f x^2*(q x+u x+r₁ x))
    let W₁ := fun x => ρ x*(f x^2*T x (Y x) (Z x - b (r x) • G x) +
      f x*T x (Y x) (H x))
    (∀ x ∈ S, f x ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,ν x) ∧
      ∀ z (a : ℝ), F x (a • z) = |a| * F x z) →
    (∀ᵐ x ∂(surfaceMeasure E3).restrict S, f x ≠ 0 →
      DifferentiableWithinAt ℝ (fun y => log (r y)) S x) →
    (∀ᵐ x ∂(surfaceMeasure E3).restrict S, f x ≠ 0 → -D x = A x + q x + u x + r₁ x) →
    ∀ᵐ x ∂(surfaceMeasure E3).restrict S,
      U₁ x = g x * (-D x) ∧
      W₁ x = ⟪fluxIntrinsicTensor F S x (Y x),gapBaseGradient S g x⟫ := by
  intro s r ψ b ρ ν T G Z f H g U₁ W₁ hF hr hD
  have hn (x) (hx : x ∈ S) : 0 ≤ g x := by
    by_cases h : χ x = 0
    · simp [g,h]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (hW x hx h).le) (exp_pos _).le
  filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs),
    band_moment_test_diff hs hχ,band_moment_test_diff hs hw,hr,hD] with x hx' hχ' hw' hr' hD'
  by_cases hz : χ x = 0
  · have h₀ : g x = 0 := by simp [g,hz]
    have h₁ := band_moment_zero_gradient hs hx' (hx x hx') hn h₀
    simp [U₁,W₁,h₀,h₁,f,hz]
  have hw₁ := hW x hx' hz
  have hf : f x ≠ 0 := mul_ne_zero hz
    (sqrt_pos_of_pos (mul_pos hw₁ (show 0 < ψ (s x) from exp_pos _))).ne'
  obtain ⟨hg,hd⟩ := band_moment_test_derivative (P := P) (F := F)
    hc η t θ d k hs hx' (hx x hx') hχ' hw' hw₁ (Y x)
      (hF x hx' hf).1 (hF x hx' hf).2 (hr' hf)
  refine ⟨?_,hd.symm⟩
  change g x = ρ x * f x^2 at hg
  unfold U₁
  rw [hg,hD' hf]
  ring

theorem band_moment_cell_test {S P : Set E3} {F : E3 → E3 → ℝ}
    {χ W : E3 → ℝ} {φ : ℝ → ℝ}
    (hs : embedded_surface S) (hx : ∀ x ∈ S, 0 < ‖x‖)
    (hc : ContDiff ℝ ∞ φ) (η t θ d k : ℝ)
    (hχ : LocallyLipschitzOn S χ) (hw : LocallyLipschitzOn S W)
    (hW : ∀ x ∈ S, χ x ≠ 0 → 0 < W x)
    (Y : E3 → E3) (D A q u r₁ : E3 → ℝ) (J : ℝ) :
    let s := fluxRadius S P d k
    let r := fluxAdjustedRadius F S P d k
    let ψ := bandPsi φ η t
    let b := bandMomentSlope φ η t
    let ρ := fun x => ψ (r x) / ψ (s x)
    let ν := fun x => gapBaseNormal S x x
    let T := fun x => joP F (x,ν x)
    let G := gapBaseGradient S (fun y => log (r y))
    let Z := fun x => ‖x‖⁻¹ • bandZ S W θ x
    let f := fun x => χ x * √(W x * ψ (s x))
    let H := fun x => (2*√(W x * ψ (s x))) • gapBaseGradient S χ x +
      (θ*f x) • (‖x‖⁻¹ • bandR S x)
    let g := fun x => χ x^2 * W x * ψ (r x)
    let U₁ := fun x => ρ x*(f x^2*A x + f x^2*(q x+u x+r₁ x))
    let W₁ := fun x => ρ x*(f x^2*T x (Y x) (Z x - b (r x) • G x) +
      f x*T x (Y x) (H x))
    (∀ x ∈ S, f x ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,ν x) ∧
      ∀ z (a : ℝ), F x (a • z) = |a| * F x z) →
    (∀ᵐ x ∂(surfaceMeasure E3).restrict S, f x ≠ 0 →
      DifferentiableWithinAt ℝ (fun y => log (r y)) S x) →
    (∀ᵐ x ∂(surfaceMeasure E3).restrict S, f x ≠ 0 → -D x = A x + q x + u x + r₁ x) →
    (∫ x in S, g x * (-D x) ∂μ) ≤
      (∫ x in S, ⟪fluxIntrinsicTensor F S x (Y x),gapBaseGradient S g x⟫ ∂μ) + J →
      (∫ x in S, U₁ x ∂μ) ≤ (∫ x in S, W₁ x ∂μ) + J := by
  intro s r ψ b ρ ν T G Z f H g U₁ W₁ hF hr hD hdiv
  have he := band_moment_cell_identity (P := P) (F := F) hs hx hc η t θ d k hχ hw hW
    Y D A q u r₁ hF hr hD
  exact (integral_congr_ae (he.mono fun _ h => h.1)).trans_le
    (hdiv.trans_eq (congrArg (· + J) (integral_congr_ae (he.mono fun _ h => h.2)).symm))

end RemovableSingularityLean.Weights
