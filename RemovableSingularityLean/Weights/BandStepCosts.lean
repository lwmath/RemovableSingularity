/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGuard
public import RemovableSingularityLean.Weights.BandLossPass

/-!
# One count with controlled normalization and discarded mass

§6. Bound the exact normalized weight by comparing
to the previous weight on the new domain. The full loss estimate
is propagated without the new interior moment.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory RemovalCriteria
open scoped RealInnerProductSpace ContDiff
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {S : Set E3} {W V : E3 → ℝ} {k φ : ℝ → ℝ} {δ : ℕ → ℝ} {i : ℕ}
variable {M η ε B C K D H τ J c α : ℝ}

@[expose] def bandStepCosts (S : Set E3) (M : ℝ) (δ : ℕ → ℝ) (i : ℕ)
    (W₀ W : E3 → ℝ) (k : ℝ → ℝ) (α J c : ℝ) (φ : ℝ → ℝ) (η C H τ : ℝ) : Prop :=
  let θ := bandExponent α c i
  let D := 2 * C ^ c
  let L := δ (i+1)*M
  let Φ := countPhi S W k θ L J
  let R := countCore S M δ (i+1)
  let Z := countNormalizer R W Φ c
  let V := countWeight R W Φ c
  1 - 3*τ ≤ (∫ x in R, W x ∂radialMeasure) ∧
    0 < Z ∧ Z ≤ C ^ c / (1 - 3*τ) ∧
    (∀ x ∈ countDomain S M δ (i+1), 0 < V x ∧ V x ≤ C ^ c / (1 - 3*τ) * exp (c*L) * W x) ∧
  (∀ x ∈ countDomain S M δ (i+1), 0 ≤ V x ∧ V x ≤
    D ^ (i+1) * exp (c * (∑ l ∈ Finset.range (i+1), δ (l+1)) * M) * W₀ x) ∧
  (∫ x in countCore S M δ (i+1) \ (countInterior S M δ (i+1) ∩ countBand M (i+1+1)),
    V x ∂radialMeasure) ≤ τ + τ ∧
  (∀ U : Set E3, MeasurableSet U → U ⊆ countDomain S M δ (i+1) →
  (∀ x ∈ U, M / 4 ≤ |logRadius x - M|) →
  let f := fun x => V x * relativeCurvatureRadius S x ^ (-4 : ℝ)
  IntegrableOn f U radialMeasure ∧ (∫ x in U, f x ∂radialMeasure) < τ) ∧
  ∀ U : Set E3, MeasurableSet U → U ⊆ countDomain S M δ (i+1) →
  (∀ x ∈ U, relativeCurvatureRadius S x ≤ H * bandCutoff (δ (i+1)*M)) →
  let f := fun x => V x * relativeCurvatureRadius S x ^ (-2 : ℝ)
  let g := bandMomentDensity S V φ η M δ (i+1)
  IntegrableOn f U radialMeasure ∧ (∫ x in U, f x ∂radialMeasure) < τ ∧
    IntegrableOn g U radialMeasure ∧ (∫ x in U, g x ∂radialMeasure) < τ

theorem band_step_costs (hB : 0 ≤ B) (hK : 0 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S : Set E3}, embedded_surface S → proper_in S P₀ → bandNeighbors S →
    ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
    (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) → ∀ N : ℕ,
    ∀ {k : ℝ → ℝ}, Continuous k → Function.support k ⊆ Icc (-1) 1 →
    (∀ v, 0 ≤ k v) → (∫ v, k v = 1) → Function.Even k →
    ∀ {J α c : ℝ}, 0 < J → 0 < α → α ≤ 1 → 0 ≤ c → c < 1 →
    ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → Monotone φ → (∀ x, x ≤ -1 → φ x = 0) →
    (∀ x, 0 ≤ x → φ x = 1) → ∀ {η : ℝ}, 0 < η →
    ∀ {τ : ℝ}, 0 < τ → 3 * τ ≤ 1 / 2 →
    ∀ {H ε η₀ C₀ : ℝ}, 2 ≤ H → 40 * δ 1 ≤ ε → 0 < η₀ → 0 ≤ C₀ →
    c < (1/1000) * η / 8 →
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      ∀ W₀ : E3 → ℝ, (∀ x ∈ S, 0 < W₀ x) →
      IntegrableOn (fun x => W₀ x * relativeCurvatureRadius S x ^ (-(2 + η₀)))
        (S ∩ initialBand M 0) radialMeasure →
      (∀ U : Set E3, MeasurableSet U → U ⊆ initialBand M 0 →
        (∀ x ∈ U, M / 4 ≤ |logRadius x - M|) →
        (∫ x in S ∩ U, W₀ x * relativeCurvatureRadius S x ^ (-(2 + η₀)) ∂radialMeasure) ≤
          C₀ * exp (-ε*M/5)) →
      let θ := bandExponent α c i
      ∀ W : E3 → ℝ, (∀ x ∈ countDomain S M δ i, 0 < W x) →
      bandRegular E3 S (countDomain S M δ i) W →
      (∀ x ∈ countDomain S M δ i, relativeCurvatureRadius S x * ‖bandZ S W θ x‖ ≤ B) →
      IntegrableOn (bandMomentDensity S W φ η M δ i) (countInterior S M δ i) radialMeasure →
      (∫ x in countInterior S M δ i, bandMomentDensity S W φ η M δ i x ∂radialMeasure) ≤ K →
      IntegrableOn W (countCore S M δ i) radialMeasure →
      (∫ x in countCore S M δ i, W x ∂radialMeasure) = 1 →
      (∫ x in countCore S M δ i \ (countInterior S M δ i ∩ countBand M (i+1)),
        W x ∂radialMeasure) ≤ τ + τ →
      let D := 2 * C ^ c
      (∀ x ∈ countDomain S M δ i, W x ≤
        D ^ i * exp (c * (∑ l ∈ Finset.range i, δ (l+1)) * M) * W₀ x) →
      let V := countWeight (countCore S M δ (i+1)) W (countPhi S W k θ (δ (i+1)*M) J) c
      bandRegular E3 S (countDomain S M δ (i+1)) V →
      IntegrableOn V (countCore S M δ (i+1)) radialMeasure →
      bandStepCosts S M δ i W₀ W k α J c φ η C H τ := by
  obtain ⟨C,hC,hq⟩ := band_guard hB hK
  refine ⟨C,hC,?_⟩
  intro S hs hp h δ hd hstep N k hk hsupp hn hone he J α c hJ ha ha' hc hu φ hf hmon hl hr η hη
    τ hτ hτ' H ε η₀ C₀ hH hsmall hη₀ hC₀ hc'
  have hD := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Real.rpow_nonneg (zero_le_one.trans hC) c)
  filter_upwards [hq hs hp h hd hstep N hk hsupp hn hone he hJ ha ha' hc hu hf hmon hl hr hη hτ hτ',
    band_loss_pass hs hp h hd hstep N hf hmon hl hr hη hc' hsmall hc hu.le hη₀ hC₀ K hD hH hτ,
    band_core_next hs hp h hd hstep N] with M hg hp' hnext
  intro i hi W₀ hw₀ hinit htail θ W hw hreg hZ hint hmoment hiW hunit hloss D hprev V hV hiV
  obtain ⟨hr',hz,hz',hle,hv⟩ := hg i hi W hw hreg hZ hint hmoment hiW hunit hloss
  refine ⟨hr',hz,hz',hv,hp' i hi W₀ hw₀ hinit htail W V hw hint hmoment hprev hV hiV ?_⟩
  intro x hx
  have hsub := count_core_subset S M δ i (hnext i hi hx)
  exact ⟨(hv x hx).1,(hv x hx).2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (exp_pos _).le)
      (hw x hsub).le)⟩

end RemovableSingularityLean.Weights
