/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandTerminalSum
public import RemovableSingularityLean.Weights.BandSwitchTensor
public import RemovableSingularityLean.LocalGeometry.JOEstimates
public import RemovableSingularityLean.LocalGeometry.TangentNormal

/-!
# The terminal error in the original chart

§6. Choose one mixed tensor bound and one bound for
the unscaled kernel before all counting parameters. The estimate
retains the indicator of the actual exceptional set.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open scoped Topology

open Bundle Manifold
open scoped RealInnerProductSpace ContDiff Manifold Bundle

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

variable {k : ℝ → ℝ}

theorem band_chart_terminal (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : closedBall (0 : E3) 1 ⊆ φ.target)
    {S : Set E3} (hS : embedded_surface S) (hp : proper_in S (ball (0 : E3) 1 \ {0}))
    (hk : Continuous k) (hs : Function.support k ⊆ Icc (-1) 1) (hn : ∀ v, 0 ≤ k v) :
    let F := fun y n => chartIntegrand φ G (y,n)
    ∃ D C : ℝ, 0 < D ∧ 0 ≤ C ∧
    ∀ {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3} {p n : E3 → E3}
      {s : Finset ℝ} {a : ℝ → E3 → ℝ} {W : E3 → ℝ} {A : ℝ},
    x ∈ countDomain S M δ (i+1) → bandFrame S M δ i x p n s a →
    (∀ y ∈ countDomain S M δ i, 0 < W y) → 0 ≤ A →
    (∀ y ∈ s, y ≠ 0 →
      relativeCurvatureRadius S x * ‖bandRaise x (bandHeightForm p a x y)‖ ≤ A) →
    ∀ {J : ℝ}, 1 ≤ J → ∀ θ : ℝ,
    let P := joP F (x,gapBaseNormal S x x)
    let L := δ (i+1)*M
    let T := bandLength L
    let g := scaledKernel k L J
    let d := relativeCurvatureRadius S x
    let Y := fun z => bandRaise x (bandHeightForm p a x z)
    let m := fun z => bandMass W (p x) (n x) (a z x)
    (∀ y ∈ terminalAtoms s 0 T, ∀ u : Bias, entryTime 0 y u = T →
      let V := fun u => entryDrop s m g θ T 0 y u • Y y
      let du := bandRaise x (fderiv ℝ (bandTerminalBias a T y) x)
      bandTerminalBias a T y x = (u : ℝ) ∧
        ∃ l r : E3, Tendsto V (𝓝[<] u) (𝓝 l) ∧ Tendsto V (𝓝[>] u) (𝓝 r) ∧
          -2 * P (l-r) du = bandTerminalTerm P Y a x s m g θ T y) ∧
    (∑ y ∈ terminalAtoms s 0 T, |bandTerminalTerm P Y a x s m g θ T y|) ≤
      (bandExceptional S W θ L J).indicator (fun _ => (2 * D * A * (A+1) / d^2) * (6 * C)) x := by
  intro F
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hi := contMDiffOn_symm_of_mem_maximalAtlas he
  obtain ⟨_,D,_,hD,hb⟩ := chartIntegrand_bounds hc hi hG (isCompact_closedBall _ _) htarget
  obtain ⟨C,hC,hk'⟩ := exists_scaledKernel_bound hk hs
  refine ⟨D,C,hD,hC,?_⟩
  intro M δ i x p n s a W A hx hf hw hA hy J hJ θ
  have hx' := ball_subset_closedBall (hp.1 hx.1.1).1
  have hu := norm_gapBaseNormal hS hx.1.1
  have hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,gapBaseNormal S x x) :=
    contDiffAt_chartIntegrand hc hi hG (htarget hx') (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
  have hP := joP_bound hg (hb x hx' _ hu).2.1.2.1
  exact band_terminal_sum hS hx hf hD.le hP hy hA hw hk hs hn hJ θ hC
    (hk' _ _ (zero_lt_one.trans_le hJ))

end RemovableSingularityLean.Weights
