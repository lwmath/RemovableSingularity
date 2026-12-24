/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRegularFrames
public import RemovableSingularityLean.Weights.BandChartExchange

/-!
# The coefficient estimate almost everywhere on the surface

§6. Choose one frame per point outside a surface null
set before choosing the preceding weight, the exponent or the bandwidth.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open InnerProductSpace Bundle Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold Bundle

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem band_ae_exchange (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : closedBall (0 : E3) 1 ⊆ φ.target)
    {S : Set E3} (hS : embedded_surface S) (hp : proper_in S (ball (0 : E3) 1 \ {0}))
    (h : bandNeighbors S) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) :
    let F := fun y n => chartIntegrand φ G (y,n)
    ∃ C H K : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ 0 ≤ K ∧ ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
    (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) → ∀ N : ℕ, ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      ∀ᵐ x ∂(surfaceMeasure E3).restrict (countDomain S M δ (i+1)),
      ∃ p n s a, bandFrame S M δ i x p n s a ∧
      ((∀ y ∈ s, y ≠ 0 →
        relativeCurvatureRadius S x * ‖bandRaise x (bandHeightForm p a x y)‖ ≤ A) →
      ∀ (W : E3 → ℝ) (θ : ℝ), 0 < θ → θ ≤ 1 →
      (∀ z ∈ countDomain S M δ i, 0 < W z) → bandRegular E3 S (countDomain S M δ i) W →
      (∀ z ∈ countDomain S M δ i, relativeCurvatureRadius S z * ‖bandZ S W θ z‖ ≤ B) →
      ∀ {J : ℝ}, 1 ≤ J →
      let L := δ (i+1)*M
      let g := scaledKernel k L J
      let T := bandLength L
      let d := relativeCurvatureRadius S x
      let Y := fun y => bandRaise x (bandHeightForm p a x y)
      let m := fun z => bandMass W (p x) (n x) (a z x)
      let Z := fun y => bandZ S W θ (bandHit p n a y x)
      let P := joP F (x,gapBaseNormal S x x)
      let Q := fun (_ : Bias) (_ y : ℝ) => (toDual ℝ E3).symm (P (Y y))
      let U := ∑ b ∈ switchPairs s 0 T, bandSwitchFactor P Y b * switchRectangle s m g θ b
      (∀ y ∈ s, y ≠ 0 → DifferentiableAt ℝ (bandLabelAverage s W p n a g θ T y) x) ∧
      (0 ≤ U ∧ U ≤ K / d^2) ∧
        |(∑ y ∈ s with y ≠ 0, -P (Y y)
          (bandRaise x (fderiv ℝ (bandLabelAverage s W p n a g θ T y) x))) -
          U +
          edgeAverage s m g θ T Q Z 0| ≤ (C/J + ε)/d^2 +
            (bandExceptional S W θ L J).indicator (fun _ => H/d^2) x) := by
  intro F
  obtain ⟨C,H,K,hC,hH,hK,hc⟩ := band_chart_exchange he hG htarget hS hp h hA hB hk hs hn hone
  refine ⟨C,H,K,hC,hH,hK,?_⟩
  intro δ hd hstep N ε hε
  filter_upwards [band_regular_frames hS hp h hd hstep N,hc hd N hε] with M hf hv
  intro i hi
  filter_upwards [hf i hi,ae_restrict_mem (count_domain_measurable hS hp M δ (i+1))] with x hx hx'
  obtain ⟨p,n,s,a,hf',hr⟩ := hx
  refine ⟨p,n,s,a,hf',?_⟩
  intro hY W θ hθ hθ' hw hreg hZ J hJ
  exact hv i hi x hx' p n s a hf' hY W θ hθ hθ' hw hreg hZ hJ hr

end RemovableSingularityLean.Weights
