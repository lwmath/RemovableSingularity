/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMeetingSplit
public import RemovableSingularityLean.Weights.BandChartSwitch
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import RemovableSingularityLean.Weights.BandChartMeeting
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The complete coefficient contribution to the edge estimate

§6. Pair the meetings in the averaged derivatives.
The kernel rectangle gives a nonnegative term and the absolute
derivative rectangle has the inverse bandwidth bound. The
derivative of the height field is separate.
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

theorem band_chart_exchange (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : closedBall (0 : E3) 1 ⊆ φ.target)
    {S : Set E3} (hS : embedded_surface S) (hp : proper_in S (ball (0 : E3) 1 \ {0}))
    (h : bandNeighbors S) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) :
    let F := fun y n => chartIntegrand φ G (y,n)
    ∃ C H K : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ 0 ≤ K ∧ ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) → ∀ N : ℕ, ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ x ∈ countDomain S M δ (i+1),
      ∀ p n s a, bandFrame S M δ i x p n s a →
      (∀ y ∈ s, y ≠ 0 →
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
      (∀ y ∈ s, y ≠ 0 → bandLabelRegular s a T y x) →
      (∀ y ∈ s, y ≠ 0 → DifferentiableAt ℝ (bandLabelAverage s W p n a g θ T y) x) ∧
      (0 ≤ U ∧ U ≤ K / d^2) ∧
        |(∑ y ∈ s with y ≠ 0, -P (Y y)
          (bandRaise x (fderiv ℝ (bandLabelAverage s W p n a g θ T y) x))) -
          U +
          edgeAverage s m g θ T Q Z 0| ≤ (C/J + ε)/d^2 +
            (bandExceptional S W θ L J).indicator (fun _ => H/d^2) x := by
  intro F
  obtain ⟨C,H,hC,hH,hc⟩ := band_chart_meeting he hG htarget hS hp h hA hB hk hs hn hone
  obtain ⟨D,hD,hsw⟩ := band_chart_switch he hG htarget hS hp
  let K := 4 * D * A^2
  have hp' : 0 ≤ ∫ v, |deriv k v| := integral_nonneg fun _ => abs_nonneg _
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨C + K * (∫ v, |deriv k v|),H,K,by positivity,hH,hK,?_⟩
  intro δ hd N ε hε
  filter_upwards [hc hd N hε] with M hm
  intro i hi x hx p n s a hf hY W θ hθ hθ' hw hreg hZ J hJ L g T d Y m Z P Q U hr
  obtain ⟨hu,hb⟩ := hm i hi x hx p n s a hf hY W θ hθ hθ' hw hreg hZ hJ hr
  have hj := zero_lt_one.trans_le hJ
  obtain ⟨_,_,hpos,hup,habs⟩ := hsw hx hf hw hY hθ hk hs hn hone hj
  have hg : ContDiff ℝ 1 g := contDiff_scaledKernel hk L J
  have hsup : HasCompactSupport g := .of_support_subset_isCompact isCompact_Icc
    (scaledKernel_support hs hj L)
  have hi' : Integrable g := hg.continuous.integrable_of_hasCompactSupport hsup
  have hd' : Integrable (deriv g) :=
    (hg.continuous_deriv le_rfl).integrable_of_hasCompactSupport hsup.deriv
  have hm' (y) (hy : y ∈ s) : 0 < m y :=
    hw (bandHit p n a y x) (hf.2.2.2.2.2.2.2.2.2.2.2.1 y hy).2.2.2
  refine ⟨hu,⟨Finset.sum_nonneg hpos,hup⟩,?_⟩
  rw [band_meeting_split hx.1.2.1 hf (show 0 < T from exp_pos _) hm' hg hi' hd' θ P] at hb
  have hR := (Finset.abs_sum_le_sum_abs _ _).trans habs
  have htri (u b c e : ℝ) : |u-b+e| ≤ |u-(b+c)+e| + |c| := by
    have hh := abs_add_le (u-(b+c)+e) c
    rwa [show u-(b+c)+e+c = u-b+e by ring] at hh
  refine le_trans ?_ ((add_le_add hb hR).trans_eq ?_)
  · exact htri _ _ _ _
  · unfold K d
    ring

end RemovableSingularityLean.Weights
