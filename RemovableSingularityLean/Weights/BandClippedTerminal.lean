/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandClipBias
public import RemovableSingularityLean.Weights.BandChartTerminal

/-!
# Clipped terminal boundary contributions

§6. At a bias endpoint the exterior one-sided
filter is empty. The clipped differential is zero there, so the
contraction is independent of the exterior trace. This bound uses
fderiv and does not assert almost everywhere differentiability.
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

theorem band_clipped_terminal (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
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
    let E := fun y => if bandTerminalBias a T y x ∈ Ioo (1/4) (3/4) then
      bandTerminalTerm P Y a x s m g θ T y else 0
    (∀ y ∈ terminalAtoms s 0 T, ∀ u : Bias, entryTime 0 y u = T →
      let V := fun u => entryDrop s m g θ T 0 y u • Y y
      let du := bandRaise x (fderiv ℝ (bandClipBias (bandTerminalBias a T y)) x)
      bandTerminalBias a T y x = (u : ℝ) ∧
        ∃ l r : E3, Tendsto V (𝓝[<] u) (𝓝 l) ∧ Tendsto V (𝓝[>] u) (𝓝 r) ∧
          -2 * P (l-r) du = E y) ∧
    (∑ y ∈ terminalAtoms s 0 T, |E y|) ≤
      (bandExceptional S W θ L J).indicator (fun _ => (2 * D * A * (A+1) / d^2) * (6 * C)) x := by
  intro F
  obtain ⟨D,C,hD,hC,h⟩ := band_chart_terminal he hG htarget hS hp hk hs hn
  refine ⟨D,C,hD,hC,?_⟩
  intro M δ i x p n s a W A hx hf hw hA hy J hJ θ P L T g d Y m E
  obtain ⟨htr,hsum⟩ := h hx hf hw hA hy hJ θ
  constructor
  · intro y hmem u hu V du
    obtain ⟨heq,l,r,hl,hr,ht⟩ := htr y hmem u hu
    refine ⟨heq,l,r,hl,hr,?_⟩
    unfold E du
    rw [band_clip_terminal hf hmem]
    split
    · exact ht
    simp
  refine le_trans (Finset.sum_le_sum ?_) hsum
  intro y _
  unfold E
  split
  · exact le_rfl
  rw [abs_zero]
  exact abs_nonneg _

end RemovableSingularityLean.Weights
