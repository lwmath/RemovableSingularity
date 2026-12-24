/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabelContraction
public import RemovableSingularityLean.Weights.BandChartActive
public import RemovableSingularityLean.Weights.BandChartEdge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The negative contraction of the actual label derivatives

§6. The derivative acts on the entire moving
jump at a fixed bias. This is the interior term in the derivative
of the bias average, before adding switch and terminal traces.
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

theorem band_chart_label (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : closedBall (0 : E3) 1 ⊆ φ.target)
    {S : Set E3} (hS : embedded_surface S) (hp : proper_in S (ball (0 : E3) 1 \ {0}))
    (h : bandNeighbors S) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) :
    let F := fun y n => chartIntegrand φ G (y,n)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) → ∀ N : ℕ, ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ x ∈ countDomain S M δ (i+1),
      ∀ p n s a, bandFrame S M δ i x p n s a →
      (∀ y ∈ s, y ≠ 0 →
        relativeCurvatureRadius S x * ‖bandRaise x (bandHeightForm p a x y)‖ ≤ A) →
      ∀ (W : E3 → ℝ) (θ : ℝ), 0 < θ → θ ≤ 1 →
      (∀ z ∈ countDomain S M δ i, 0 < W z) → bandRegular E3 S (countDomain S M δ i) W →
      (∀ z ∈ countDomain S M δ i, relativeCurvatureRadius S z * ‖bandZ S W θ z‖ ≤ B) →
      ∀ {J : ℝ}, 0 < J →
      let L := δ (i+1)*M
      let g := scaledKernel k L J
      let T := bandLength L
      let d := relativeCurvatureRadius S x
      let Y := fun y => bandRaise x (bandHeightForm p a x y)
      let m := fun z => bandMass W (p x) (n x) (a z x)
      let Z := fun y => bandZ S W θ (bandHit p n a y x)
      let P := joP F (x,gapBaseNormal S x x)
      let Q := fun (_ : Bias) (_ y : ℝ) => (toDual ℝ E3).symm (P (Y y))
      (∀ᵐ u ∂biasMeasure, ∀ y ∈ s, y ≠ 0 →
        DifferentiableAt ℝ (bandLabel s W p n a g θ T y u) x) ∧
      Integrable (bandLabelContraction s W p n a g θ T P x) biasMeasure ∧
        |(∫ u, bandLabelContraction s W p n a g θ T P x u ∂biasMeasure) +
          edgeAverage s m g θ T Q Z 0| ≤ (C/J + ε)/d^2 := by
  intro F
  obtain ⟨C,hC,hc⟩ := band_chart_active he hG htarget hS hp h hA hB hk hs hn hone
  refine ⟨C,hC,?_⟩
  intro δ hd N ε hε
  filter_upwards [hc hd N hε] with M hm
  intro i hi x hx p n s a hf hY W θ hθ hθ' hw hreg hZ J hJ L g T d Y m Z P Q
  obtain ⟨hint,hb⟩ := hm i hi x hx p n s a hf hY W θ hθ hθ' hw hreg hZ hJ
  have hg := contDiff_scaledKernel hk L J
  have hi' : Integrable g := hg.continuous.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact isCompact_Icc (scaledKernel_support hs hJ L))
  have hl := band_label_contraction hf hw hreg hg hi' θ (show 0 < T from exp_pos _) P
  have heq : bandLabelContraction s W p n a g θ T P x =ᵐ[biasMeasure]
      bandActiveContraction s W p n a g θ T P x := hl.mono fun _ h => h.2
  refine ⟨hl.mono (fun _ h => h.1),hint.congr heq.symm,?_⟩
  rw [integral_congr_ae heq]
  exact hb

end RemovableSingularityLean.Weights
