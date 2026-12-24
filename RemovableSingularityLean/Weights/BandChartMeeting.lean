/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandTraceTotal
public import RemovableSingularityLean.Weights.BandChartTrace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exceptional terminal error in the actual average derivative

§6. Only strict meetings remain in the
trace correction. The terminal error is supported on the
exceptional set, including simultaneous arrivals.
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

theorem band_chart_meeting (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : closedBall (0 : E3) 1 ⊆ φ.target)
    {S : Set E3} (hS : embedded_surface S) (hp : proper_in S (ball (0 : E3) 1 \ {0}))
    (h : bandNeighbors S) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) :
    let F := fun y n => chartIntegrand φ G (y,n)
    ∃ C H : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) → ∀ N : ℕ, ∀ {ε : ℝ}, 0 < ε →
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
      (∀ y ∈ s, y ≠ 0 → bandLabelRegular s a T y x) →
      (∀ y ∈ s, y ≠ 0 → DifferentiableAt ℝ (bandLabelAverage s W p n a g θ T y) x) ∧
        |(∑ y ∈ s with y ≠ 0, -P (Y y)
          (bandRaise x (fderiv ℝ (bandLabelAverage s W p n a g θ T y) x))) -
        (∑ y ∈ s with y ≠ 0, -P (Y y) (bandRaise x (bandMeetingTrace s a m g θ T y x))) +
          edgeAverage s m g θ T Q Z 0| ≤ (C/J + ε)/d^2 +
            (bandExceptional S W θ L J).indicator (fun _ => H/d^2) x := by
  intro F
  obtain ⟨C,hC,hc⟩ := band_chart_trace he hG htarget hS hp h hA hB hk hs hn hone
  obtain ⟨D,K,hD,hK,hk'⟩ := band_clipped_terminal he hG htarget hS hp hk.continuous hs hn
  let H := 2 * D * A * (A+1) * (6*K)
  refine ⟨C,H,hC,by unfold H; positivity,?_⟩
  intro δ hd N ε hε
  filter_upwards [hc hd N hε] with M hm
  intro i hi x hx p n s a hf hY W θ hθ hθ' hw hreg hZ J hJ L g T d Y m Z P Q hr
  have ht : 0 < T := exp_pos _
  let w := fun b z => bandMass W (p z) (n z) (a b z)
  obtain ⟨hu,hb⟩ := hm i hi x hx p n s a hf hY W θ hθ hθ' hw hreg hZ
    (zero_lt_one.trans_le hJ) hr
  have hterm := (hk' hx hf hw hA.le hY hJ θ).2
  have heq : (2 * D * A * (A+1) / d^2) * (6*K) = H / d^2 := by unfold H; ring
  change (∑ y ∈ terminalAtoms s 0 T, |if bandTerminalBias a T y x ∈ Ioo (1/4) (3/4) then
    bandTerminalTerm P Y a x s m g θ T y else 0|) ≤
      (bandExceptional S W θ L J).indicator (fun _ => (2 * D * A * (A+1) / d^2) * (6*K)) x at hterm
  rw [heq] at hterm
  have ht' := (Finset.abs_sum_le_sum_abs _ _).trans hterm
  rw [band_trace_total hf ht hr w g θ P Y] at hb
  refine ⟨hu,?_⟩
  exact (show ∀ a b c e : ℝ, |a-c+e| ≤ |a-(b+c)+e| + |b| from fun a b c e => by
    have hh := abs_add_le (a-(b+c)+e) b
    rwa [show a-(b+c)+e+b = a-c+e by ring] at hh) _ _ _ _ |>.trans (add_le_add hb ht')

end RemovableSingularityLean.Weights
