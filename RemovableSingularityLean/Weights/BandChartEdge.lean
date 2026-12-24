/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandEdgeProjection
public import RemovableSingularityLean.Weights.BandProjection
public import RemovableSingularityLean.Weights.BandSwitchTensor
public import RemovableSingularityLean.LocalGeometry.TangentNormal
public import RemovableSingularityLean.OrderedLine.PerturbScaling
import Mathlib.Tactic.Positivity

/-!
# Uniform error for the projected edge operator

§6. Compare the edge operator of the actual
transported logarithmic derivatives with that of the preceding
field on the hits. The threshold is uniform in the averaging
kernel, its bandwidth and the list of frame labels.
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

theorem band_chart_edge (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : closedBall (0 : E3) 1 ⊆ φ.target)
    {S : Set E3} (hS : embedded_surface S) (hp : proper_in S (ball (0 : E3) 1 \ {0}))
    (h : bandNeighbors S) {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i) (N : ℕ)
    {A B ε : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hε : 0 < ε) :
    let F := fun y n => chartIntegrand φ G (y,n)
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ x ∈ countDomain S M δ (i+1),
      ∀ p n s a, bandFrame S M δ i x p n s a →
      (∀ y ∈ s, y ≠ 0 →
        relativeCurvatureRadius S x * ‖bandRaise x (bandHeightForm p a x y)‖ ≤ A) →
      ∀ (W : E3 → ℝ) (θ : ℝ), 0 < θ → θ ≤ 1 →
      (∀ z ∈ countDomain S M δ i, 0 < W z) →
      (∀ z ∈ countDomain S M δ i, relativeCurvatureRadius S z * ‖bandZ S W θ z‖ ≤ B) →
      ∀ {k : ℝ → ℝ}, Continuous k → Function.support k ⊆ Icc (-1) 1 →
      (∀ v, 0 ≤ k v) → (∫ v, k v = 1) → ∀ {J : ℝ}, 0 < J →
      let L := δ (i+1)*M
      let g := scaledKernel k L J
      let T := bandLength L
      let d := relativeCurvatureRadius S x
      let Y := fun y => bandRaise x (bandHeightForm p a x y)
      let m := fun z => bandMass W (p x) (n x) (a z x)
      let V := fun y => bandRaise x (bandHitForm S W (bandHit p n a y) x) - θ • bandR S x
      let Z := fun y => bandZ S W θ (bandHit p n a y x)
      let P := joP F (x,gapBaseNormal S x x)
      let Q := fun (_ : Bias) (_ y : ℝ) => (toDual ℝ E3).symm (P (Y y))
      |edgeAverage s m g θ T Q V 0 - edgeAverage s m g θ T Q Z 0| ≤ ε / d^2 := by
  intro F
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hi := contMDiffOn_symm_of_mem_maximalAtlas he
  obtain ⟨_,D,_,hD,hb⟩ := chartIntegrand_bounds hc hi hG (isCompact_closedBall _ _) htarget
  let η := ε / (2 * D * A)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [band_projection hS h hd N hB hη] with M hm
  intro i hi' x hx p n s a hf hY W θ hθ hθ' hw hZ k hk hs hn hone J hJ L g T d Y m V Z P Q
  have hx' := ball_subset_closedBall (hp.1 hx.1.1).1
  have hu := norm_gapBaseNormal hS hx.1.1
  have hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,gapBaseNormal S x x) :=
    contDiffAt_chartIntegrand hc hi hG (htarget hx') (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
  have hh : ∀ (v : E3) (t : ℝ), F x (t • v) = |t| * F x v := chartIntegrand_smul φ hG x
  have h0 := hf.2.2.2.2.2.2.2.1
  have hm' (y) (hy : y ∈ s) : 0 < m y :=
    hw (bandHit p n a y x) (hf.2.2.2.2.2.2.2.2.2.2.2.1 y hy).2.2.2
  have hr : 0 < ‖x‖ := hx.1.2.1
  have hd' : 0 < d := div_pos (cappedRadius_pos hS (by positivity) hx.1.1) hr
  have hz := hm i hi' x hx p n s a hf W θ ((abs_of_pos hθ).trans_le hθ') hZ
  refine (band_edge_projection (V := V) (Z := Z) (Y := Y) hg hh (hb x hx' _ hu).2.1.2.1
    hm' h0 hθ (show 0 < T from exp_pos _) (continuous_scaledKernel hk L J)
    (scaledKernel_support hs hJ L) (scaledKernel_nonneg hn hJ L)
    ((integral_scaledKernel hJ k L).trans hone) hD hA hd' hη hY hz).trans_eq ?_
  rw [show 2 * D * A * η = ε from mul_div_cancel₀ _ (by positivity)]

end RemovableSingularityLean.Weights
