/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentTransition
public import RemovableSingularityLean.Weights.BandMomentZ
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Both signed estimates after summing windows at a positive count

§7. The entrance and exit estimates use a common
weighted norm at the current level. The remaining recurrence and
terminal error are supplied by the geometric operator and the
exceptional set. Take the common tolerance small enough also for the
radial and cutoff terms in the discontinuous test.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set Metric MeasureTheory OneSidedCurvature LocalGeometry IntrinsicFlux
open scoped ContDiff RealInnerProductSpace

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

/-- Choose σ using only stability and ellipticity. After the corresponding
flux bound is known, shrink the upper bound on η from the moment induction.
The additive constant is fixed before the terminal exponent ϑ. -/
theorem band_moment_window_tolerance {α β ξ l K₀ N₀ Cs A : ℝ}
    (hα : 0 < α) (hβ : α < β) (hξ : 0 < ξ) (hl : 0 < l)
    (hK : 0 < K₀) (hN : 0 ≤ N₀) (hCs : 0 ≤ Cs) (hA : 0 < A)
    (B₀ : ℝ → ℝ) (hB₀ : ∀ σ, 0 ≤ B₀ σ) (K B D₀ k₀ d₀ v₀ : ℝ) :
    let b := (α+β)/2
    let q := b/α
    let Γ := 2*β^2*q^2/(β^2-b^2)
    let p := 5*K₀^2+D₀^2
    let v := min (min 1 (ξ^2/(192*p))) (min (ξ/(Γ*(K+1))) v₀)
    let H₀ := (4+4*(1/l))*(1+Cs)
    let D₁ := 2*K₀*N₀ + l/4*(40/(k₀*d₀))^2
    ∃ σ L₀ : ℝ, 0 < σ ∧ D₁*(2*H₀+2) ≤ L₀ ∧
    ∀ η₁ : ℝ, 0 < η₁ → ∃ η₂ : ℝ, 0 < η₂ ∧ η₂ ≤ η₁ ∧
    ∀ η ∈ Ioo (0:ℝ) η₂,
      let L := exp (η*A)
      let D := L*(1+B)
      let r₀ := √(v*η^2/(D*(A^2*L)))
      let Cc := D*r₀^(-η) + L*B
      let Cz := Γ*(K*Cc+1)
      let C₂ := (1+Cs)*(3*Cc + 2*(1/l)*Cz)
      let C₃ := 12/ξ*(p*Cc)
      let A₁ := η*((K₀+2)*N₀ + 1 + B₀ σ) + σ/2
      η ≤ 1 ∧ A₁*(2*H₀+2) + (η*K₀^2 + σ/2) ≤ ξ/8 ∧
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ Cz ≤ C₀ ∧ A₁*(2*C₂) + C₃ ≤ C₀ ∧ η^2*D₁*(2*C₂) ≤ C₀ ∧
      ∀ {ϑ : ℝ}, 0 < ϑ → ϑ < α → ∃ ζ : ℝ, 0 < ζ ∧
        ∀ {N : ℕ} {c : ℝ}, N*c ≤ log (2*α/ϑ) → 2*A*η + ζ*(N*c) ≤ log q := by
  intro b q Γ p v H₀ D₁
  obtain ⟨η₀,hη₀,hz⟩ := band_moment_z_tolerance hα hβ hA.le
  let Z := 2*H₀+2
  have hH : 0 < H₀ := by unfold H₀; positivity
  have hZ : 0 < Z := by unfold Z; positivity
  let σ := ξ/(8*(Z+1))
  have hσ : 0 < σ := by unfold σ; positivity
  let T := ((K₀+2)*N₀ + 1 + B₀ σ)*Z + K₀^2
  have hT : 0 < T := by
    have := hB₀ σ
    unfold T
    positivity
  refine ⟨σ,D₁*Z,hσ,le_rfl,?_⟩
  intro η₁ hη₁
  let η₂ := min η₁ (min η₀ (min 1 (ξ/(16*T))))
  refine ⟨η₂,by unfold η₂; positivity,min_le_left _ _,?_⟩
  intro η hη L D r₀ Cc Cz C₂ C₃ A₁
  obtain ⟨_,h'⟩ := le_min_iff.mp hη.2.le
  obtain ⟨h₀,h''⟩ := le_min_iff.mp h'
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h''
  refine ⟨h₁,?_,max (max 0 Cz) (max (A₁*(2*C₂)+C₃) (η^2*D₁*(2*C₂))),
    (le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _),
    hz η ⟨hη.1,h₀⟩⟩
  have h₃ : σ * (8*(Z+1)) = ξ := div_mul_cancel₀ _ (by positivity)
  have h₄ := (le_div_iff₀ (by positivity : 0 < 16*T)).mp h₂
  unfold T at h₄
  change A₁*Z + (η*K₀^2 + σ/2) ≤ ξ/8
  unfold A₁
  linarith only [h₃,h₄]

/-- The cutoff cost, ordinary energy and three estimates used in the moment induction at step i+1. -/
theorem band_moment_window_count {I : E3 → E3 → ℝ} {K A B : ℝ} {χ : E3 → ℝ}
    {F : Finset ℕ} {u e s : ℕ → E3 → ℝ} {R : ℕ → ℝ}
    {S : Set E3} {δ : ℕ → ℝ} {M α ε J c η H τ C₁ : ℝ} {i N : ℕ} {k φ : ℝ → ℝ}
    {β ξ ζ ρ Q a σ l K₀ B₀ N₀ D₀ k₀ d₀ L₀ C₀ : ℝ}
    (hα : 0 < α) (hβ : α < β) (hξ : 0 < ξ) (hg : 4*ξ < min (1-β^2) (a/2)/2)
    (hσ : 0 < σ) (hl' : 0 < l) (hK₀ : 0 < K₀) (hN₀ : 0 ≤ N₀)
    (hB₀ : 0 ≤ B₀) (ha : a ≤ svAreaFactor*l/4) (ha' : a ≤ l/8) (hQ : 0 ≤ Q)
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hζ : 0 ≤ ζ) (hρ : 0 ≤ ρ) (hi : i < N)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hη : 0 < η) (hη' : η ≤ 1) (hτ : 3*τ ≤ 1/2)
    (hδ : 0 ≤ δ (i+1+1)*M) (hA : 0 < A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hmass : 0 < initialMass S α ε M) (hε : ε ∈ Icc (0:ℝ) 1)
    {Cs : ℝ} (hCs : 0 ≤ Cs) {v₀ : ℝ} (hv₀ : 0 < v₀) (X Y₀ T W₀ W₁ Z₂ R₁ U₁ : ℕ → ℝ) (hT : ∀ n ∈ F, 0 ≤ T n) :
    let b := (α+β)/2
    let q := b/α
    let Γ := 2*β^2*q^2/(β^2-b^2)
    let p := 5*K₀^2+D₀^2
    let v := min (min 1 (ξ^2/(192*p))) (min (ξ/(Γ*(K+1))) v₀)
    let W := bandIterate S α ε M δ k J c
    let j := i+1
    let U := countCore S M δ j
    let d := relativeCurvatureRadius S
    let t := bandCutoff (δ (j+1)*M)/1000
    let ψ := bandPsi φ η t
    let E := {x ∈ U | M/4 ≤ |logRadius x - M|}
    let R₀ := {x ∈ U | d x ≤ H*bandCutoff (δ j*M)}
    let Z := fun l => bandZ S (W l) (bandExponent α c l)
    let P := fun l x => ⟪fluxIntrinsicTensor I S x (Z l x),Z l x⟫
    let V := fun l x => χ x^2*W j x*ψ (d x)*P l x
    let r := fun l => √(∫ x in U, V l x ∂radialMeasure)
    let g := fun n => bandAnnularMomentDensity (W j) (u n) (s n) φ η t (R n)
    let C := fun n x => (u n x^2 + e n x^2)*W j x*ψ (s n x)
    let Y := fun n x => u n x^2*W j x*ψ (s n x)*P j x
    let L := exp (η*A)
    let D := L*(1+B)
    let r₀ := √(v*η^2/(D*(A^2*L)))
    let Cc := D*r₀^(-η) + L*B
    let Cz := Γ*(K*Cc+1)
    let H₀ := (4+4*(1/l))*(1+Cs)
    let C₂ := (1+Cs)*(3*Cc + 2*(1/l)*Cz)
    let C₃ := 12/ξ*(p*Cc)
    let D₁ := 2*K₀*N₀ + l/4*(40/(k₀*d₀))^2
    let A₁ := η*((K₀+2)*N₀ + 1 + B₀) + σ/2
    let M₁ := fun n => ∫ x in U, g n x ∂radialMeasure
    let V₁ := fun n => ∫ x in U, C n x ∂radialMeasure
    let Zp := fun n => ∫ x in U, Y n x ∂radialMeasure
    let m := ∑ n ∈ F, M₁ n
    let E₁ := Q + η^2*m
    2*A*η + ζ*(N*c) ≤ log q →
    A₁*(2*H₀+2) + (η*K₀^2 + σ/2) ≤ ξ/8 →
    D₁*(2*H₀+2) ≤ L₀ → Cz ≤ C₀ → A₁*(2*C₂) + C₃ ≤ C₀ → η^2*D₁*(2*C₂) ≤ C₀ →
    bandStepCosts S M δ i (initialWeight S α ε M) (W i) k α J c φ η C₁ H τ →
    IntegrableOn (W j) U radialMeasure → (∫ x in U, W j x ∂radialMeasure) = 1 →
    (∀ x ∈ U, ‖joP I (x,gapBaseNormal S x x)‖ ≤ K ∧
      ∀ w, ⟪gapBaseNormal S x x,w⟫ = 0 → 0 ≤ joP I (x,gapBaseNormal S x x) w w) →
    ContinuousOn χ U → (∀ x ∈ U, χ x^2 ≤ 1) → (∀ x ∈ countInterior S M δ j, χ x = 1) →
    (∀ x ∈ U, χ x^2 = ∑ n ∈ F, u n x^2) →
    (∀ᵐ x ∂radialMeasure.restrict U, (∑ n ∈ F, e n x^2) ≤ B*χ x^2 +
      B*(E.indicator (fun _ => 1) x + R₀.indicator (fun y => d y ^ (-2:ℝ)) x)) →
    (∀ x ∈ U, ∀ n ∈ F, u n x ≠ 0 ∨ e n x ≠ 0 →
      0 < s n x ∧ s n x ≤ A*(‖x‖/R n)*d x ∧ |log (d x) - log (s n x)| ≤ A) →
    (∀ l ≤ j, IntegrableOn (V l) U radialMeasure) →
    (∀ n ∈ F, IntegrableOn (g n) U radialMeasure ∧
      IntegrableOn (C n) U radialMeasure ∧ IntegrableOn (Y n) U radialMeasure) →
    (∀ n ∈ F,
      (3/4 * X n + (svAreaFactor*l/4)*η*T n ≤ Y₀ n + R₁ n +
        η * ((K₀+2)*N₀*W₀ n + Z₂ n + K₀^2*η^2*M₁ n) +
        (B₀ + σ/(2*η))*W₁ n + σ/2 * η^2*M₁ n ∧
      l/8 * η^2*M₁ n ≤ X n + η^2 * D₁ * W₀ n) ∧
      R₁ n ≤ 3*(ξ/48)*η^2*M₁ n + 1/(4*(ξ/48))*U₁ n) →
    (∀ n ∈ F, W₁ n ≤ 2*η*W₀ n + 2*η^3*M₁ n) →
    (∀ n ∈ F, W₀ n ≤ (1+Cs)*(3*V₁ n + 2*Z₂ n + η^2*M₁ n) ∧ U₁ n ≤ p * V₁ n ∧
      Z₂ n ≤ 1/l*Zp n) →
    (∀ m < j, r (m+1) ≤ (1+c*ζ)*r m +
      c*bandExponent α c m * (exp (A*η) * √Q) + c*ρ) →
    (N*c*ρ)^2 ≤ v*η^2*m + 1 →
      (∑ n ∈ F, V₁ n) ≤ v₀*η^2*m + Cc ∧
      (∑ n ∈ F, Zp n) ≤ β^2*Q + ξ*E₁ + C₀ ∧
      (∑ n ∈ F, W₀ n) ≤ H₀*E₁ + C₂ ∧
      3/4 * (∑ n ∈ F, X n) + a*η*(∑ n ∈ F, T n) ≤
        (∑ n ∈ F, Y₀ n) + ξ/4*E₁ + C₀ ∧
      a*η^2*m ≤ (∑ n ∈ F, X n) + L₀*η^2*E₁ + C₀ := by
  intro b q Γ p v W j U d t ψ E R₀ Z P V r g C Y L D r₀ Cc Cz H₀ C₂ C₃ D₁ A₁ M₁ V₁ Zp m E₁
    hq hsmall hL₀ hCz hC₂ hC₃ hcost hiw hone hjet hχ hχ' hχ₁ hpart he hscale
    hV₀ hint hwin hen hstab hstep herr
  have hb : 0 < b := by unfold b; linarith only [hα,hβ]
  have hb' : b < β := by unfold b; linarith only [hβ]
  have hβ' := hα.trans hβ
  have hgap : 0 < β^2-b^2 := by nlinarith only [hb,hb']
  have hΓ : 0 < Γ := by
    have hq' : 0 < q := div_pos hb hα
    unfold Γ
    positivity
  have hp' : 0 < p := by unfold p; positivity
  have hv : 0 < v := by unfold v; positivity
  have hL : 0 < L := exp_pos _
  have hD : 0 < D := by unfold D; positivity
  have hCc : 0 ≤ Cc := add_nonneg
    (mul_nonneg hD.le (rpow_nonneg (sqrt_nonneg _) _)) (mul_nonneg hL.le hB)
  have hCz' : 0 ≤ Cz := by unfold Cz; positivity
  obtain ⟨hM,hV,hC,hinit,hout⟩ :=
    band_moment_count_costs (I := I) (i := i) (s := s) (R := R)
      hs hp hc hmon hl hr hη hη' hτ hδ hA hB hv hK hmass hε
      hcost hiw hone hjet hχ hχ' hχ₁ hpart he hscale (hV₀ _ (Nat.zero_le _)) (hV₀ _ le_rfl) hint
  let V₂ := ∑ n ∈ F, V₁ n
  change 0 ≤ V₂ at hV
  change V₂ ≤ v*η^2*m + Cc at hC
  change r 0 ≤ exp (A*η) * √(K*V₂) at hinit
  have hm : 0 ≤ m := Finset.sum_nonneg hM
  have hz : (∑ n ∈ F, Zp n) ≤ β^2*Q + ξ*E₁ + Cz := by
    have hsum : (√(K*V₂))^2 + (N*c*ρ)^2 ≤ (K+1)*v*η^2*m + (K*Cc+1) := by
      rw [sq_sqrt (mul_nonneg hK hV)]
      linarith only [mul_le_mul_of_nonneg_left hC hK,herr]
    have htol : Γ*((K+1)*v*η^2) ≤ ξ*η^2 := by
      have h' : v ≤ ξ/(Γ*(K+1)) := (min_le_right _ _).trans (min_le_left _ _)
      rw [le_div_iff₀' (by positivity)] at h'
      rw [← mul_assoc Γ,← mul_assoc Γ]
      exact mul_le_mul_of_nonneg_right h' (sq_nonneg _)
    exact band_moment_z (r := r) (j := j) (N := N) (C := Cz) hα hβ hc₀ hc₁ hζ hA.le hη
      (sqrt_nonneg _) hρ hi (fun _ _ => sqrt_nonneg _) hinit hstep hQ hm hξ hsum
      hq htol le_rfl j le_rfl _ hout
  have hβξ : β^2+ξ ≤ 2 := by
    linarith only [hg,hξ,min_le_left (1-β^2) (a/2)]
  have hcut : V₂ ≤ min 1 (ξ^2/(192*p))*η^2*m + Cc := by
    have h' : v ≤ min 1 (ξ^2/(192*p)) := min_le_left _ _
    exact hC.trans (add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h' (sq_nonneg η)) hm) _)
  have htransition : V₂ ≤ v₀*η^2*m + Cc := by
    have h' : v ≤ v₀ := (min_le_right _ _).trans (min_le_right _ _)
    exact hC.trans (add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h' (sq_nonneg η)) hm) _)
  exact ⟨htransition,hz.trans (add_le_add_right hCz _),
    band_moment_window_total (d := d₀) (k := k₀) (D₀ := D₀) (β := β)
      hη hσ hl' hK₀ hN₀ hB₀ ha ha' hQ hξ hCs hCc hCz' hβξ
      F X Y₀ T W₀ W₁ Z₂ M₁ R₁ U₁ V₁ Zp hT hM hwin hen hstab hcut hz
      hsmall hC₂ hL₀ hC₃⟩

end RemovableSingularityLean.Weights
