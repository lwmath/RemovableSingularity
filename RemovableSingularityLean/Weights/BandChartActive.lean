/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandActiveError
public import RemovableSingularityLean.Weights.BandHitBound
public import RemovableSingularityLean.Weights.BandChartEdge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform contraction estimate for the differentiated active density

§6. The coefficient is fixed before choosing the scales,
bandwidth or number of labels. The derivative acts inside the two
integrals. Switches, terminal entries and differentiation of the
height gradient are separate contributions.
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

theorem band_chart_active (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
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
      Integrable (bandActiveContraction s W p n a g θ T P x) biasMeasure ∧
        |(∫ u, bandActiveContraction s W p n a g θ T P x u ∂biasMeasure) +
          edgeAverage s m g θ T Q Z 0| ≤ (C/J + ε)/d^2 := by
  intro F
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hi := contMDiffOn_symm_of_mem_maximalAtlas he
  obtain ⟨_,D,_,hD,hb⟩ := chartIntegrand_bounds hc hi hG (isCompact_closedBall _ _) htarget
  let C := (∫ v, |deriv k v|) * (D*A*(2*B+1+A))
  have hi' : 0 ≤ ∫ v, |deriv k v| := integral_nonneg fun _ => abs_nonneg _
  refine ⟨C,by unfold C; positivity,?_⟩
  intro δ hd N ε hε
  filter_upwards [band_hit_bound hS h hd N hB, band_chart_edge he hG htarget hS hp h hd N hA hB hε]
    with M hv he'
  intro i hi₀ x hx p n s a hf hY W θ hθ hθ' hw hreg hZ J hJ L g T d Y m Z P Q
  have hx' := ball_subset_closedBall (hp.1 hx.1.1).1
  have hu := norm_gapBaseNormal hS hx.1.1
  have hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,gapBaseNormal S x x) :=
    contDiffAt_chartIntegrand hc hi hG (htarget hx') (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
  have hr : 0 < ‖x‖ := hx.1.2.1
  have hd' : 0 < d := div_pos (cappedRadius_pos hS (by positivity) hx.1.1) hr
  have hV := hv i hi₀ x hx p n s a hf W θ ((abs_of_pos hθ).trans_le hθ') hZ
  have hE := he' i hi₀ x hx p n s a hf hY W θ hθ hθ' hw hZ hk.continuous hs hn hone hJ
  obtain ⟨hi₁,hk'⟩ := band_active_error hS hr hf hw hreg hθ hθ' hd' hD hA
    (joP_bound hg (hb x hx' _ hu).2.1.2.1) (contDiff_scaledKernel hk L J)
    (scaledKernel_support hs hJ L) (scaledKernel_nonneg hn hJ L) (show 0 < T from exp_pos _)
    hY hV
  refine ⟨hi₁,?_⟩
  rw [integral_abs_deriv_scaledKernel hJ hk L] at hk'
  refine le_trans ?_ ((add_le_add hk' hE).trans_eq (by unfold C; ring))
  exact (show ∀ a b c : ℝ, |a+c| ≤ |a+b|+|b-c| from fun a b c => by
    simpa only [add_sub_assoc,sub_sub_cancel] using abs_sub (a+b) (b-c)) _ _ _

end RemovableSingularityLean.Weights
