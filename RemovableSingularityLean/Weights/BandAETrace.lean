/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandTraceEstimate
public import RemovableSingularityLean.Weights.BandAEExchange

/-!
# The edge bound on the height and coefficient jets

§6. Use the actual shape and every orthonormal tangent
frame. The estimate applies to supplied Hessian columns and charges
their uniform relative Jacobi residual once. No assertion about
weak Hessians or their existence is implicit here.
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

theorem band_ae_trace (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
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
      ∀ e : Fin 2 → E3, Orthonormal ℝ e → (∀ j, ⟪gapBaseNormal S x x,e j⟫ = 0) →
      let ν := gapBaseNormal S x x
      let D := fun j => gapTangentialShape S (gapBaseNormal S x) x (e j)
      let c := bandLabelAverage s W p n a g θ T
      let f := bandHeight p a
      let av := fun V : ℝ → ℝ => ∫ u, bandA g θ s 0 (fun y => a y x) m T V u ∂biasMeasure
      ∀ (B' : ℝ → Fin 2 → E3) {η : ℝ}, 0 ≤ η →
        (∀ y ∈ s, y ≠ 0 → |bandHeightResidual F x ν e D (f y) (B' y)| ≤ η / d^2) →
        |(∑ y ∈ s with y ≠ 0, bandProductTrace F x ν e D (f y) (c y) (B' y)) -
          av (fun y => P (Y y) (Y y)) - av (fun _ => 1) * (‖x‖^2 * joQ F (x,ν) e D) +
          edgeAverage s m g θ T Q Z 0 - U| ≤ (C/J + ε + η)/d^2 +
            (bandExceptional S W θ L J).indicator (fun _ => H/d^2) x) := by
  intro F
  obtain ⟨C,H,K,hC,hH,hK,hc⟩ := band_ae_exchange he hG htarget hS hp h hA hB hk hs hn hone
  refine ⟨C,H,K,hC,hH,hK,?_⟩
  intro δ hd hstep N ε hε
  filter_upwards [hc hd hstep N hε] with M hv
  intro i hi
  filter_upwards [hv i hi,ae_restrict_mem (count_domain_measurable hS hp M δ (i+1))] with x hx hx'
  obtain ⟨p,n,s,a,hf,hr⟩ := hx
  refine ⟨p,n,s,a,hf,?_⟩
  intro hY W θ hθ hθ' hw hreg hZ J hJ L g T d Y m Z P Q U
  obtain ⟨h₁,h₂,h₃⟩ := hr hY W θ hθ hθ' hw hreg hZ hJ
  refine ⟨h₁,h₂,?_⟩
  intro e he' ht ν D c f av B' η hη hR
  have hν : ‖ν‖ = 1 := norm_gapBaseNormal hS hx'.1.1
  have hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,ν) :=
    contDiffAt_chartIntegrand (contMDiffOn_of_mem_maximalAtlas he)
      (contMDiffOn_symm_of_mem_maximalAtlas he) hG (htarget (ball_subset_closedBall (hp.1 hx'.1.1).1))
      (norm_ne_zero_iff.mp (hν.trans_ne one_ne_zero))
  have hj := zero_lt_one.trans_le hJ
  have hk' : Continuous g := (contDiff_scaledKernel hk L J).continuous
  have hsup := scaledKernel_support hs hj L
  have hi' : Integrable g := hk'.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsup)
  have hc' : Function.support g ⊆ Iic (L+J) := fun _ h => (hsup h).2
  rw [add_div,add_right_comm]
  exact band_trace_estimate hg (chartIntegrand_smul φ hG x) hν he' ht hf hx'.1.2.1 hw
    hk' hi' hc' ((integral_scaledKernel hj k L).trans hone) hθ (show 0 < T from exp_pos _)
    (scaledKernel_nonneg hn hj L) D B' (div_nonneg hη (sq_nonneg d)) hR h₃

end RemovableSingularityLean.Weights
