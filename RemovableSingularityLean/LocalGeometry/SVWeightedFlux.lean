/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVWeightedPoint
import RemovableSingularityLean.LocalGeometry.SVWeightedIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Weighted second variation on a patch

§2. The localization weight has compact support.
The normal speed need not vanish at the chart boundary. The
correction term involves the gradient of the weight linearly.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {x : Plane} {u : Plane → ℝ}
local notation "Z" => (fun y => (X y, N y))
local notation "Y₀" => joDual X
local notation "ρ" => joArea X

open MeasureTheory
variable {A : Plane → E3 →L[ℝ] E3} {f : Plane → Fin 2 → E3} {r : ℝ} {Y : E3 → E3}
local notation "Disk" => ball (0 : Plane) r
local notation "K" => closedBall (0 : Plane) r

variable
    (hc : ∀ x ∈ closedBall (0 : Plane) r, ContDiffAt ℝ 2 X x)
    (hi : ∀ x ∈ closedBall (0 : Plane) r, Function.Injective (D X x))
    (hN : ∀ x ∈ closedBall (0 : Plane) r, ContDiffAt ℝ 1 N x)
    (hn : ∀ x ∈ closedBall (0 : Plane) r, ‖N x‖ = 1)
    (ht : ∀ x ∈ closedBall (0 : Plane) r, ∀ v, ⟪N x, D X x v⟫ = 0)
    (hg : ∀ x ∈ closedBall (0 : Plane) r, ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    (hh : ∀ x ∈ ball (0 : Plane) r, ∀ᶠ y in 𝓝 (X x), ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hshape : ∀ x ∈ ball (0 : Plane) r, (∀ i, A x (D X x (b i)) = D N x (b i)) ∧
      (∀ v w, ⟪A x v, w⟫ = ⟪v, A x w⟫) ∧ A x (N x) = 0 ∧ Orthonormal ℝ (f x) ∧
      (∀ i, ⟪N x, f x i⟫ = 0) ∧ joCurvature F (X x,N x) (f x) (fun i => A x (f x i)) = 0)
    (hu : ∀ x ∈ closedBall (0 : Plane) r, ContDiffAt ℝ 1 u x)
    (w : Plane → ℝ) (hw : ∀ x ∈ closedBall (0 : Plane) r, ContDiffAt ℝ 1 w x)
    (hk : HasCompactSupport w) (htw : tsupport w ⊆ ball (0 : Plane) r)
    (hY : ContDiff ℝ 1 Y) (he : ∀ x ∈ ball (0 : Plane) r, Y (X x) = u x • N x)
include hc hi hN hn ht hg hh hshape hu hw hk htw hY he

private theorem sv_weighted_both :
    IntegrableOn (fun x => w x * (svForm F X N A f u x -
      ρ x * secondVariationDensity F Y (X x) (N x)) +
      ρ x * u x ^ 2 * svCorrection F (X x,N x) (A x) (f x) (svGrad X w x)) Disk ∧
    (∫ x in Disk, w x * (svForm F X N A f u x -
      ρ x * secondVariationDensity F Y (X x) (N x)) +
      ρ x * u x ^ 2 * svCorrection F (X x,N x) (A x) (f x) (svGrad X w x)) = 0 := by
  let G := svWeight X (w * (u * u)) (svC F ∘ Z)
  let V := svNewtonTest X (w * (u * u)) (svB F ∘ Z)
  have hc' (x) (hx : x ∈ K) : ContDiffAt ℝ 1 Z x :=
    ((hc x hx).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).prodMk (hN x hx)
  have ht' x hx i := ht x hx (b i)
  have hp (x) (hx : x ∈ K) : ContDiffAt ℝ 1 (w * (u * u)) x :=
    (hw x hx).mul ((hu x hx).mul (hu x hx))
  refine sv_weighted_divergence (V := V) (G := G) ?_ ?_ hN ?_
  · intro j i
    have hv : tsupport (V j i) ⊆ tsupport w := by
      refine closure_mono fun x hx h => hx ?_
      simp [V, svNewtonTest, svWeight, h]
    refine ⟨?_, hk.of_isClosed_subset (isClosed_tsupport _) hv, hv.trans htw⟩
    exact fun x hx => sv_newton_smooth (hc x hx) (hi x hx) (ht' x hx)
      (hp x hx) ((sv_fields (hg x hx)).1.comp x (hc' x hx)) j i
  · intro j
    have hv : tsupport (G j) ⊆ tsupport w := by
      refine closure_mono fun x hx h => hx ?_
      simp [G, svWeight, h]
    refine ⟨?_, hk.of_isClosed_subset (isClosed_tsupport _) hv, hv.trans htw⟩
    exact fun x hx => sv_weight_smooth (hc x hx) (hi x hx) (ht' x hx)
      (hp x hx) ((sv_fields (hg x hx)).2.comp x (hc' x hx)) j
  · intro x hx
    obtain ⟨hT, hA, hzero, hf, htf, hS⟩ := hshape x hx
    have h := ball_subset_closedBall hx
    have hd := isOpen_ball.eventually_mem hx
    rw [Finset.sum_add_distrib]
    exact sv_weighted_point (hc x h) (hd.mono fun y hy => hi y (ball_subset_closedBall hy))
      (hN x h) (hn x h) (hd.mono fun y hy => ht' y (ball_subset_closedBall hy))
      (hg x h) (hh x hx) hT hA hzero hf htf hS (hu x h) (hw x h) hY (hd.mono he)

/-- Integrability of the complete localized expression without
regularity hypotheses on the choice of orthonormal frame. -/
theorem sv_weighted_integrable :
    IntegrableOn (fun x => w x * (svForm F X N A f u x -
      ρ x * secondVariationDensity F Y (X x) (N x)) +
      ρ x * u x ^ 2 * svCorrection F (X x,N x) (A x) (f x) (svGrad X w x)) Disk :=
  (sv_weighted_both hc hi hN hn ht hg hh hshape hu w hw hk htw hY he).1

/-- Localization of the normal variation identity with a compactly
supported scalar weight. -/
theorem sv_weighted_integral :
    (∫ x in Disk, w x * (svForm F X N A f u x -
      ρ x * secondVariationDensity F Y (X x) (N x)) +
      ρ x * u x ^ 2 * svCorrection F (X x,N x) (A x) (f x) (svGrad X w x)) = 0 :=
  (sv_weighted_both hc hi hN hn ht hg hh hshape hu w hw hk htw hY he).2

end RemovableSingularityLean.LocalGeometry
