/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentFlux
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differentiating the flux test and replacing its radial vector

§7. Differentiate the square of the test along the
incoming ray at the regular point. In the replacement estimates
keep the factor b in the defect, exactly as in the radius inequality.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real MeasureTheory IntrinsicFlux OneSidedCurvature LocalGeometry
open scoped Topology RealInnerProductSpace ContDiff

/-- Here Q is the squared cutoff times the weight before multiplication
by ψ. Its radial derivative consists of the Z component and a remainder R.
The statement also applies at zeros of the cutoff. -/
theorem band_moment_radial_test {φ : ℝ → ℝ} {η : ℝ}
    (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hd : ∀ x, deriv φ x ≤ 2) (hη : 0 < η)
    (t : ℝ) (F : E3 → E3 → ℝ) (S : Set E3) (s f Q : E3 → ℝ)
    (x Z : E3) (R : ℝ) (γ : ℝ → E3) (hx : γ 0 = x) (hs : 0 < s x) :
    let e := fluxDirection S s x
    let a := fluxRadialA F S x e
    let b := fun y => bandMomentSlope φ η t (s y)
    let g := fun y => f y * √(b y)
    let ψ := bandPsi φ η t
    0 ≤ a → HasDerivAt (s ∘ γ) 1 0 →
    HasDerivAt (Q ∘ γ) (Q x * ⟪Z,e⟫ + R) 0 →
    (∀ᶠ u in 𝓝 0, f (γ u)^2 = Q (γ u) * ψ (s (γ u))) →
    HasDerivAt (g ∘ γ) ⟪gapBaseGradient S g x,e⟫ 0 →
      fluxSurfaceTest F S s g x + 3/4 * f x^2 * (b x^2 * a / s x^2) ≤
        f x^2 * ⟪b x • ((a / s x) • e),Z⟫ + R * ψ (s x) * b x * a / s x := by
  intro e a b g ψ ha hray hQ hψ hg
  let c := η^2/64 * deriv φ (η/32 * (log (s x) - log t))
  have hs₀ : 0 < (s ∘ γ) 0 := by simpa only [Function.comp_apply,hx] using hs
  obtain ⟨hb,hb'⟩ := band_moment_flux_slope hc hmon hl hr hd hη t (log (s x))
  rw [exp_log hs] at hb hb'
  have hlog : HasDerivAt (fun u => log (s (γ u))) (1 / s x) 0 := by
    simpa only [Function.comp_apply,hx] using hray.log hs₀.ne'
  have hp := hQ.mul ((show HasDerivAt
    (fun z => bandPsi φ η t (exp z) * bandMomentSlope φ η t (exp z))
    (-(b x^2-c)*ψ (s x)) (log (s (γ 0))) by rw [hx];exact hb).comp 0 hlog)
  have he : (fun u => (g ∘ γ) u * (g ∘ γ) u) =ᶠ[𝓝 0]
      (fun u => (Q ∘ γ) u *
        (ψ (exp (log (s (γ u)))) * bandMomentSlope φ η t (exp (log (s (γ u)))))) := by
    filter_upwards [hψ,hray.continuousAt.eventually (lt_mem_nhds hs₀)] with u hu hu'
    have hpos : 0 < s (γ u) := hu'
    have hn : 0 ≤ b (γ u) := (half_pos hη).le.trans
      (band_moment_slope hc hmon hl hr hη _ _).1
    rw [exp_log hpos,← sq,Function.comp_apply]
    change (f (γ u) * √(b (γ u)))^2 = _
    rw [mul_pow,hu,sq_sqrt hn,mul_assoc]
    rfl
  have heq := (hg.mul hg).unique (hp.congr_of_eventuallyEq he)
  simp only [Function.comp_apply,hx,exp_log hs] at heq
  have hder : 2 * g x * ⟪gapBaseGradient S g x,e⟫ =
      (Q x * ⟪Z,e⟫ + R) * (ψ (s x) * b x) +
        Q x * (-(b x^2 - c) * ψ (s x) * (1 / s x)) := by
    change ⟪gapBaseGradient S g x,e⟫ * g x + g x * ⟪gapBaseGradient S g x,e⟫ = _ at heq
    exact (by ring : 2 * g x * ⟪gapBaseGradient S g x,e⟫ =
      ⟪gapBaseGradient S g x,e⟫ * g x + g x * ⟪gapBaseGradient S g x,e⟫).trans heq
  have hf : f x^2 = Q x * ψ (s x) := hx ▸ hψ.self_of_nhds
  have hcost : 3/4 * b x^2 ≤ b x^2 - c := hb'
  have hineq := mul_le_mul_of_nonneg_right hcost
    (by positivity : 0 ≤ f x^2 * a / s x^2)
  rw [hf] at hineq
  change 2 * g x * a / s x * ⟪gapBaseGradient S g x,e⟫ + _ ≤ _
  rw [real_inner_smul_left,real_inner_smul_left,real_inner_comm Z e,hf]
  simp only [div_eq_mul_inv,← inv_pow] at hineq hder ⊢
  linarith only [hineq,congrArg (fun y => y * a * (s x)⁻¹) hder]

/-- G is X, R is PX, and p is the truncated radial vector on the right
of the radius estimate. V is its inverse image under P, with V = 0 on
the cores. The hypotheses on V and G−V are inverse ellipticity. -/
theorem band_moment_pairing {G R p V Z : E3} {η K J : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1) (hK : 0 < K)
    (hJ : ⟪p,V⟫ = J) (hcross : ⟪R,V⟫ = ⟪p,G⟫)
    (hV : ‖V‖^2 ≤ K*J) (hw : ‖G - V‖^2 ≤ K*⟪R - p,G - V⟫) :
    let D := R - p
    η * (⟪p,Z⟫ + 3/4 * (⟪R,G⟫ - J)) ≤
      η * ⟪R,Z⟫ + (K+2)*‖D‖^2 + η^2 * (‖Z‖^2 + K*J) ∧
    J/2 ≤ ⟪R,G⟫ + 2*K*‖D‖^2 := by
  intro D
  have h₀ : 0 ≤ ⟪D,G-V⟫ := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hw) hK
  have h₁ : ⟪D,G-V⟫ ≤ K * ‖D‖^2 := by
    have hc := (le_abs_self _).trans (abs_real_inner_le_norm D (G-V))
    apply (mul_le_mul_iff_right₀ hK).mp
    have ht : ‖G-V‖^2 ≤ K*⟪D,G-V⟫ := hw
    linarith only [ht,mul_le_mul_of_nonneg_left hc hK.le,sq_nonneg (K*‖D‖ - ‖G-V‖)]
  have he : ⟪R,G⟫ - J = ⟪D,G-V⟫ + 2*⟪D,V⟫ := by
    simp only [D,inner_sub_left,inner_sub_right,hJ,hcross]
    ring
  have hu : 2*η*⟪D,V⟫ ≤ ‖D‖^2 + η^2 * (K*J) := by
    have h := (le_abs_self _).trans (abs_real_inner_le_norm D V)
    linarith only [mul_le_mul_of_nonneg_left h hη.le,sq_nonneg (‖D‖ - η*‖V‖),
      mul_le_mul_of_nonneg_left hV (sq_nonneg η)]
  have hz : η*(⟪p,Z⟫ - ⟪R,Z⟫) ≤ ‖D‖^2 + η^2 * ‖Z‖^2 := by
    have h := (neg_le_abs _).trans (abs_real_inner_le_norm D Z)
    have h' : ⟪D,Z⟫ = ⟪R,Z⟫ - ⟪p,Z⟫ := inner_sub_left _ _ _
    linarith only [mul_le_mul_of_nonneg_left h hη.le,sq_nonneg (‖D‖ - η*‖Z‖),
      sq_nonneg (‖D‖ + η*‖Z‖),congrArg (fun t => η*t) h']
  constructor
  · rw [he]
    linarith only [hu,hz,mul_le_of_le_one_left h₀ hη',h₁,
      mul_nonneg hK.le (sq_nonneg ‖D‖),sq_nonneg ‖D‖,
      mul_nonneg (sq_nonneg η) ((sq_nonneg _).trans hV)]
  have h := (neg_le_abs _).trans (abs_real_inner_le_norm D V)
  apply (mul_le_mul_iff_right₀ hK).mp
  linarith only [mul_le_mul_of_nonneg_left h hK.le,hV,
    sq_nonneg (2*K*‖D‖ - ‖V‖),mul_nonneg hK.le h₀,congrArg (fun t => K*t) he]

/-- Compare the two flux terms on the same surface, including its cores.
On the deleted cores take the inverse radial vector v equal to zero. -/
theorem band_moment_pair_point {φ : ℝ → ℝ} {η l K : ℝ}
    (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hd : ∀ x, deriv φ x ≤ 2) (hη : 0 < η) (hη' : η ≤ 1)
    (hl' : 0 < l) (hK : 0 < K) (t : ℝ) (F : E3 → E3 → ℝ) (S P : Set E3)
    (d k : ℝ) (f Q r : E3 → ℝ) (Z : E3 → E3) (x : E3) :
    let Ω := fluxOmega S P d k
    let s := fluxRadius S P d k
    let e := fluxDirection S s
    let a := fun x => fluxRadialA F S x (e x)
    let b := fun x => bandMomentSlope φ η t (s x)
    let g := fun x => f x * √(b x)
    let G := fun x => gapBaseGradient S (fun y => log (fluxAdjustedRadius F S P d k y)) x
    let X := fun x => b x • G x
    let R := fun x => b x • fluxIntrinsicTensor F S x (G x)
    let p := fun x => b x • Ω.indicator (fun y => (a y / s y) • e y) x
    let J := Ω.indicator (fun x => b x^2 * a x / s x^2)
    let M := fun x => (f x / s x)^2
    let E₁ := fun x => b x^2 * (f x^2 * ‖fluxRadiusDefect F S P d k x‖^2)
    let U := fun x => f x^2 * ⟪R x,X x⟫
    let Y := fun x => f x^2 * ⟪R x,Z x⟫
    let W := fun x => f x^2 * ‖Z x‖^2
    let T := fluxSurfaceTest F S s g
    let C := fun x => if f x = 0 then 0 else
      r x * bandPsi φ η t (s x) * b x * a x / s x
    (f x ≠ 0 → ∃ v : E3, ⟪p x,v⟫ = J x ∧ ⟪R x,v⟫ = ⟪p x,X x⟫ ∧
      ‖v‖^2 ≤ K*J x ∧ ‖X x-v‖^2 ≤ K*⟪R x-p x,X x-v⟫) →
    (x ∈ Ω → f x ≠ 0 → 0 < s x ∧ l ≤ a x ∧ a x ≤ K ∧
      ∃ γ : ℝ → E3, γ 0 = x ∧ HasDerivAt (s ∘ γ) 1 0 ∧
      HasDerivAt (Q ∘ γ) (Q x * ⟪Z x,e x⟫ + r x) 0 ∧
      (∀ᶠ u in 𝓝 0, f (γ u)^2 = Q (γ u) * bandPsi φ η t (s (γ u))) ∧
      HasDerivAt (g ∘ γ) ⟪gapBaseGradient S g x,e x⟫ 0) →
    η * (Ω.indicator T x + 3/4 * U x - (Y x + Ω.indicator C x)) -
      η^2 * (W x + K^2 * η^2 * M x) ≤ (K+2) * E₁ x ∧
    l/8 * η^2 * Ω.indicator M x - U x ≤ 2*K * E₁ x := by
  intro Ω s e a b g G X R p J M E₁ U Y W T C hv ho
  by_cases hn : f x = 0
  · by_cases hx : x ∈ Ω <;>
      simp [T,C,fluxSurfaceTest,U,Y,W,E₁,M,hx,g,hn]
  obtain ⟨v,hv,hc',hv',hw⟩ := hv hn
  have hD : f x^2 * ‖R x-p x‖^2 = E₁ x := by
    unfold R p
    rw [← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_left_comm]
    rfl
  have hh : Ω.indicator T x + 3/4 * f x^2 * J x ≤
      f x^2 * ⟪p x,Z x⟫ + Ω.indicator C x ∧
      l/4 * η^2 * Ω.indicator M x ≤ f x^2 * J x ∧
      f x^2 * J x ≤ K * η^2 * M x := by
    by_cases hx : x ∈ Ω
    · obtain ⟨hs,ha,ha',γ,hx',hs',hQ,hf,hg⟩ := ho hx hn
      have ha₀ := hl'.le.trans ha
      obtain ⟨h₁,h₂⟩ := band_moment_slope hc hmon hl hr hη t (s x)
      simp only [J,p,C,Set.indicator_of_mem hx,ite_eq_right hn]
      refine ⟨band_moment_radial_test hc hmon hl hr hd hη t F S s f Q x
        (Z x) (r x) γ hx' hs ha₀ hs' hQ hf hg,?_⟩
      have h₃ := mul_le_mul (pow_le_pow_left₀ (half_pos hη).le h₁ 2) ha hl'.le (sq_nonneg _)
      have h₄ := mul_le_mul (pow_le_pow_left₀ ((half_pos hη).le.trans h₁) h₂ 2)
        ha' ha₀ (sq_nonneg _)
      unfold M
      rw [div_pow]
      have h₅ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ f x^2 * (s x^2)⁻¹)
      have h₆ := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ f x^2 * (s x^2)⁻¹)
      change (f x^2 * (s x^2)⁻¹) * ((η/2)^2*l) ≤
        (f x^2 * (s x^2)⁻¹) * (b x^2*a x) at h₅
      change (f x^2 * (s x^2)⁻¹) * (b x^2*a x) ≤
        (f x^2 * (s x^2)⁻¹) * (η^2*K) at h₆
      simp only [div_eq_mul_inv] at h₅ h₆ ⊢
      constructor <;> linarith only [h₅,h₆]
    simp [J,p,hx]
    exact mul_nonneg (mul_nonneg hK.le (sq_nonneg _)) (sq_nonneg _)
  obtain ⟨h₁,h₂⟩ := band_moment_pairing (Z := Z x) hη hη' hK hv hc' hv' hw
  have ha := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (f x))
  have hb := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (f x))
  rw [← hD]
  unfold U Y W
  constructor
  · linarith only [ha,mul_le_mul_of_nonneg_left hh.1 hη.le,
      mul_le_mul_of_nonneg_left hh.2.2 (by positivity : 0 ≤ η^2*K)]
  linarith only [hb,hh.2.1]

end RemovableSingularityLean.Weights
