/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentInduction
public import RemovableSingularityLean.Weights.BandFixedCosts
public import RemovableSingularityLean.Weights.BandLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Applying the finite induction on the selected sequence

§6 and §7. The height bound is the
input to the existing count estimate. The annular and first-test
inputs remain explicit at each scale. In particular this lemma does
not assert that these inputs hold for large J and small c.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory RemovalCriteria
open scoped Topology RealInnerProductSpace ContDiff

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {S : Set E3} {α : ℝ}

theorem band_moment_selected (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) (hstart : bandStart S α) (ha : 0 < α) (ha' : α < 1)
    {A₀ : ℝ} (hA : 0 ≤ A₀)
    (hY : ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) → ∀ N : ℕ,
      ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ x ∈ countDomain S M δ (i+1),
        ∀ p n s a, bandFrame S M δ i x p n s a → ∀ y ∈ s,
          y ≠ 0 → relativeCurvatureRadius S x * ‖bandRaise x (bandHeightForm p a x y)‖ ≤ A₀) :
    ∃ η₀ C₀ : ℝ, 0 < η₀ ∧ η₀ < 1 ∧ 0 < C₀ ∧
    ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (dyadicRate (growthArea S) ∘ j) atTop (𝓝 α) ∧
      (∀ ε ∈ Ioc (0:ℝ) 1, ∀ b : ℝ, ∀ γ : ℝ, 0 < γ → ∀ᶠ i in atTop,
        let M := initialScale (j i)
        let W := initialWeight S α ε M
        let g := fun x => W x * relativeCurvatureRadius S x ^ (-(2 + η₀))
        0 < initialMass S α ε M ∧
        Real.exp (-γ * M) ≤ (initialMass S α ε M)⁻¹ ∧
        (initialMass S α ε M)⁻¹ ≤ Real.exp (γ * M) ∧
        IntegrableOn W (S ∩ initialBand M 0) radialMeasure ∧
        (∫ x in S ∩ initialBand M 0, W x ∂radialMeasure) = 1 ∧
        (∀ x ∈ S, 0 < W x ∧
          ‖‖x‖ • gapBaseGradient S (fun y => Real.log (W y)) x -
            α • (‖x‖ • gapBaseGradient S (fun y => Real.log ‖y‖) x)‖ ≤ ε) ∧
        IntegrableOn g (S ∩ initialBand M b) radialMeasure ∧
        (∫ x in S ∩ initialBand M b, g x ∂radialMeasure) ≤ C₀ ∧
        ∀ A : Set E3, MeasurableSet A → A ⊆ initialBand M b →
          (∀ x ∈ A, M / 4 ≤ |logRadius x - M|) →
          (∫ x in S ∩ A, g x ∂radialMeasure) ≤ C₀ * Real.exp (-ε * M / 5)) ∧
      ∀ a : ℝ, 0 < a → ∃ β ξ : ℝ, α < β ∧ β < 1 ∧ 0 < ξ ∧
      4 * ξ < min (1 - β^2) (a / 2) / 2 ∧
      ∀ L : ℝ, ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ η₀ ∧
      ∀ η ∈ Ioo (0:ℝ) η₁, L * η^2 ≤ ξ ∧
      ∀ A C : ℝ, 0 ≤ C →
      let K₁ := A^2 * exp (η*A) * (12*C / min (1 - β^2) (a / 2) / η^2)
      ∃ K : ℝ, 1 ≤ K ∧ C₀ < K ∧ K₁ < K ∧
      ∀ {ϑ : ℝ}, 0 < ϑ → ϑ < α →
      let B₀ := exp (2 * log (2 * α / ϑ)) * (1 + (A₀+1)*α + log (2 * α / ϑ))
      ∃ C₁ : ℝ, 1 ≤ C₁ ∧
      ∀ {k : ℝ → ℝ}, Continuous k → Function.support k ⊆ Icc (-1) 1 →
      (∀ v, 0 ≤ k v) → (∫ v, k v = 1) → Function.Even k →
      ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → Monotone φ → (∀ x, x ≤ -1 → φ x = 0) →
      (∀ x, 0 ≤ x → φ x = 1) →
      ∀ {J c : ℝ}, 0 < J → 0 < c → c ≤ 1/6 → c < (1/1000) * η / 8 →
      ∃ N : ℕ, 0 < N ∧ (∀ i < N, ϑ < bandExponent α c i) ∧
      ϑ/2 ≤ bandExponent α c N ∧ bandExponent α c N ≤ ϑ ∧
      N * c ≤ log (2 * α / ϑ) ∧
      (∑ i ∈ Finset.range N, c * bandExponent α c i) = α - bandExponent α c N ∧
      ∀ ε ∈ Ioc (0:ℝ) 1, ∀ D : ℝ, 0 < D → 40*D ≤ ε →
      ∃ δ : ℕ → ℝ, δ 1 = D ∧ (∀ i, 0 < δ i) ∧
      (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ min (1/4) ((1/1000 + 1/20) * ϑ / 12)) ∧
      ∀ {H τ : ℝ}, 2 ≤ H → 0 < τ → 3 * τ ≤ 1 / 2 → ∀ᶠ q in atTop,
      let M := initialScale (j q)
      let W := bandIterate S α ε M δ k J c
      let V := countInterior S M δ
      let f := fun j => bandMomentDensity S (W j) φ η M δ j
      let costs := fun i => bandStepCosts S M δ i (initialWeight S α ε M) (W i)
        k α J c φ η C₁ H τ
      let Φ := fun i => countPhi S (W i) k (bandExponent α c i) (δ (i+1)*M) J
      (∀ i ≤ N, (∀ l < i, 0 < countNormalizer (countCore S M δ (l+1)) (W l) (Φ l) c) ∧
        IntegrableOn (W i) (countCore S M δ i) radialMeasure ∧
        (∫ x in countCore S M δ i, W i x ∂radialMeasure) = 1 ∧
        (∀ x ∈ countDomain S M δ i, 0 < W i x) ∧
        bandRegular E3 S (countDomain S M δ i) (W i) ∧
        (i < N → bandRegular E3 S (countDomain S M δ (i+1)) (Φ i))) ∧
      (∀ i ≤ N, ∀ x ∈ countDomain S M δ i,
        relativeCurvatureRadius S x * ‖bandZ S (W i) (bandExponent α c i) x‖ ≤ B₀) ∧
      ((∀ i < N, (∀ l ≤ i, 0 < l → IntegrableOn (f l) (V l) radialMeasure ∧
          (∫ x in V l, f l x ∂radialMeasure) ≤ K) →
        (∀ l ≤ i, costs l) →
        let j := i+1
        ∃ (χ : E3 → ℝ) (F : Finset ℕ) (u s : ℕ → E3 → ℝ) (R : ℕ → ℝ)
          (B T Z X P D : ℝ),
          let U := countCore S M δ j
          let t := bandCutoff (δ (j+1)*M)/1000
          let g := fun n => bandAnnularMomentDensity (W j) (u n) (s n) φ η t (R n)
          let m := ∑ n ∈ F, ∫ x in U, g n x ∂radialMeasure
          ContinuousOn χ U ∧ (∀ x ∈ U, χ x ^ 2 ≤ 1) ∧ (∀ x ∈ V j, χ x = 1) ∧
          (∀ x ∈ U, χ x ^ 2 = ∑ n ∈ F, (u n x)^2) ∧
          (∀ x ∈ U, ∀ n ∈ F, u n x ≠ 0 →
            let d := relativeCurvatureRadius S x
            0 < s n x ∧ s n x ≤ A*(‖x‖ / R n)*d ∧ |log d - log (s n x)| ≤ A) ∧
          (∀ n ∈ F, IntegrableOn (g n) U radialMeasure) ∧
          0 ≤ B ∧ 0 ≤ T ∧ D^2 = Z + X - 2*P ∧
          Z ≤ β^2*B + ξ * (B + η^2*m) + C ∧
          3/4 * X + a*η*T ≤ P + ξ/4 * (B + η^2*m) + C ∧
          a*η^2*m ≤ X + L*η^2 * (B + η^2*m) + C ∧
          B ≤ √B * D + ξ * (B + η^2*m + η*T) + C) →
      (∀ i < N, costs i) ∧
      ∀ j ≤ N, 0 < j →
        let g := fun x => W j x * relativeCurvatureRadius S x ^ (-(2 + η/2))
        IntegrableOn (f j) (V j) radialMeasure ∧
        (∫ x in V j, f j x ∂radialMeasure) ≤ K₁ ∧
        IntegrableOn g (V j) radialMeasure ∧
        (∫ x in V j, g x ∂radialMeasure) ≤ K₁ ∧
        ∀ s ≥ bandCutoff (δ (j+1)*M)/1000,
          bandPsi φ η (bandCutoff (δ (j+1)*M)/1000) s = s ^ (-η)) := by
  obtain ⟨η₀,C₀,hη₀,hη₀',hC₀,j,hj,ht,hinit,hfixed⟩ :=
    band_fixed_costs hs hp h hstart ha ha'.le hA hY
  refine ⟨η₀,C₀,hη₀,hη₀',hC₀,j,hj,ht,hinit,?_⟩
  intro a ha₀
  obtain ⟨β,ξ,hβ,hβ',hξ,hg⟩ := band_moment_tolerance ha ha' ha₀
  refine ⟨β,ξ,hβ,hβ',hξ,hg,?_⟩
  intro L
  let η₁ := min η₀ (ξ / (|L|+1))
  have hη₁ : η₁ ≤ η₀ := min_le_left _ _
  refine ⟨η₁,by unfold η₁; positivity,hη₁,?_⟩
  intro η hη
  have hη' := hη.2.trans_le hη₁
  have hu := hη'.trans hη₀'
  have hsmall : L * η^2 ≤ ξ := by
    have hh := (le_div_iff₀ (by positivity : 0 < |L| + 1)).mp
      (hη.2.le.trans (min_le_right _ _))
    have ht' : η^2 ≤ η := by nlinarith only [hη.1,hu]
    exact (mul_le_mul (by linarith only [le_abs_self L] : L ≤ |L|+1) ht'
      (sq_nonneg _) (by positivity)).trans (by rwa [mul_comm])
  refine ⟨hsmall,?_⟩
  intro A C hC K₁
  obtain ⟨K,hK⟩ := exists_gt (max 1 (max C₀ K₁))
  obtain ⟨hK',h₀,h₁⟩ := (show 1 < K ∧ C₀ < K ∧ K₁ < K by
    simpa only [max_lt_iff] using hK)
  refine ⟨K,hK'.le,h₀,h₁,?_⟩
  intro ϑ hϑ hϑ' B₀
  obtain ⟨C₁,hC₁,hcost⟩ := hfixed hϑ hϑ' h₀.le
  refine ⟨C₁,hC₁,?_⟩
  intro k hk hk' hnn hone he φ hf hmon hl hr J c hJ hc hc' hsmall'
  obtain ⟨N,hN,hmin,hlo,hhi,hlog,hsum,hlevels⟩ := band_levels hϑ hϑ' hu hc hc' hsmall'
  refine ⟨N,hN,hmin,hlo,hhi,hlog,hsum,?_⟩
  intro ε hε D hD hD'
  obtain ⟨δ,hδ,hd,hstep,_⟩ := hlevels D hD
  refine ⟨δ,hδ,hd,hstep,?_⟩
  intro H τ hH hτ hτ'
  have hm := initial_scale_top.comp hj.tendsto_atTop
  have hq := hcost hk hk' hnn hone he hJ hε hd
    (fun i hi => (hstep i hi).trans (min_le_left _ _)) c
    ⟨hc.le,by linarith only [hc']⟩ N hlog hf hmon hl hr hη.1 hη'.le hsmall'
    (by rwa [hδ]) hH hτ hτ'
  filter_upwards [hq,hm.eventually (eventually_ge_atTop (0:ℝ))] with q hq' hM
  intro M W V f costs Φ
  obtain ⟨hall,hZ,hpass⟩ := hq'
  refine ⟨hall,hZ,?_⟩
  intro hfirst
  apply band_moment_induction hs hp hf hmon hl hr hη.1 hd hM hξ hg hC hsmall h₁.le
  · intro l hl'
    have hh := hall l hl'
    exact ⟨hh.2.1,hh.2.2.2.1⟩
  · exact hpass
  exact hfirst

end RemovableSingularityLean.Weights
