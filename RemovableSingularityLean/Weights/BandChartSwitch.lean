/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFrameSwitch
public import RemovableSingularityLean.Weights.BandSwitchTensor
public import RemovableSingularityLean.LocalGeometry.TangentNormal

/-!
# Interior exchanges for the vertical Hessian in a chart

§6. The tensor bound is uniform on the closed chart
ball and is chosen before the levels, labels and masses.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open Bundle Manifold
open scoped RealInnerProductSpace ContDiff Topology Manifold Bundle

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem band_chart_switch (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : closedBall (0 : E3) 1 ⊆ φ.target)
    {S : Set E3} (hS : embedded_surface S) (hp : proper_in S (ball (0 : E3) 1 \ {0})) :
    let F := fun y n => chartIntegrand φ G (y,n)
    ∃ D : ℝ, 0 < D ∧
    ∀ {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3} {p n : E3 → E3}
      {s : Finset ℝ} {a : ℝ → E3 → ℝ} {W : E3 → ℝ} {A : ℝ},
    x ∈ countDomain S M δ (i+1) → bandFrame S M δ i x p n s a →
    (∀ y ∈ countDomain S M δ i, 0 < W y) →
    (∀ y ∈ s, y ≠ 0 →
      relativeCurvatureRadius S x * ‖bandRaise x (bandHeightForm p a x y)‖ ≤ A) →
    ∀ {θ J : ℝ} {k : ℝ → ℝ}, 0 < θ → ContDiff ℝ 1 k → Function.support k ⊆ Icc (-1) 1 →
    (∀ v, 0 ≤ k v) → (∫ v, k v = 1) → 0 < J →
    let d := relativeCurvatureRadius S x
    let P := joP F (x,gapBaseNormal S x x)
    let L := δ (i+1)*M
    let T := bandLength L
    let Y := fun y => bandRaise x (bandHeightForm p a x y)
    let m := fun y => bandMass W (p x) (n x) (a y x)
    let g := scaledKernel k L J
    let U := fun b => bandSwitchFactor P Y b * switchRectangle s m g θ b
    let R := fun b => bandSwitchFactor P Y b * switchRectangle s m (deriv g) θ b
    (∀ u : Bias, bandA g θ s 0 (fun y => a y x) m T Y u =
      ∑ y ∈ s with y ≠ 0, entryDrop s m g θ T 0 y u • Y y) ∧
    (∀ b ∈ switchPairs s 0 T,
      let V := fun u => entryDrop s m g θ T 0 b.1 u • Y b.1 +
        entryDrop s m g θ T 0 b.2 u • Y b.2
      let du := bandRaise x (fderiv ℝ (fun z => (0 - a b.2 z) / (a b.1 z - a b.2 z)) x)
      ∃ u : Bias, (u : ℝ) = (0 - b.2) / (b.1 - b.2) ∧
        ∃ l r : E3, Tendsto V (𝓝[<] u) (𝓝 l) ∧ Tendsto V (𝓝[>] u) (𝓝 r) ∧
          -2 * P (l-r) du = U b + R b) ∧
    (∀ b ∈ switchPairs s 0 T, 0 ≤ U b) ∧
      (∑ b ∈ switchPairs s 0 T, U b) ≤ 4 * D * A^2 / d^2 ∧
      (∑ b ∈ switchPairs s 0 T, |R b|) ≤ 4 * D * A^2 / d^2 * ((∫ v, |deriv k v|) / J) := by
  intro F
  obtain ⟨D,hD,hP⟩ := band_switch_tensor he hG htarget
  refine ⟨D,hD,?_⟩
  intro M δ i x p n s a W A hx hf hw hy θ J k hθ hk hs hn hone hJ
  have hx' := ball_subset_closedBall (hp.1 hx.1.1).1
  exact band_frame_switch hS hD.le (hP x hx' _ (norm_gapBaseNormal hS hx.1.1)) hx hf hw hy
    hθ hk hs hn hone hJ

end RemovableSingularityLean.Weights
