/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOTranslateGradient
public import RemovableSingularityLean.LocalGeometry.JOAreaCommuteSum
import RemovableSingularityLean.LocalGeometry.JOTranslatePoint

/-!
# Weak Jacobi equation for translations on C² patches

§2. Apply the C¹ commutator to the unit normal and the
two weighted rows of the vertical Hessian. The integral is in chart
coordinates with the area density. The pointwise frame and shape
need no separate measurability assumptions, since contractions agree
with continuous chart expressions.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology Set Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

open MeasureTheory

/-- Weak translation equation for the normal component of a constant
vector. By `jo_translate_gradient` its gradient is A a. Integrating by
parts moves the divergence onto the test and leaves q(a·n) − R(a).
The hypotheses on A describe the symmetric extension of dn by zero,
and the last entry of hs is the stationary trace equation. -/
theorem jo_translation {r : ℝ} {F : E3 → E3 → ℝ} {X N : Plane → E3}
    {A : Plane → E3 →L[ℝ] E3} {f : Plane → Fin 2 → E3}
    (hc : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 2 X x)
    (hi : ∀ x ∈ closedBall 0 r, Function.Injective (D X x))
    (hN : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 1 N x)
    (hn : ∀ x ∈ closedBall 0 r, ‖N x‖ = 1)
    (ht : ∀ x ∈ closedBall 0 r, ∀ i, ⟪N x, D X x (b i)⟫ = 0)
    (hg : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 3 (Function.uncurry F) (X x, N x))
    (hh : ∀ x ∈ ball 0 r, ∀ᶠ y in 𝓝 (X x), ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hs : ∀ x ∈ ball 0 r, (∀ i, A x (D X x (b i)) = D N x (b i)) ∧
      (∀ v w, ⟪A x v, w⟫ = ⟪v, A x w⟫) ∧ A x (N x) = 0 ∧ Orthonormal ℝ (f x) ∧
      (∀ i, ⟪N x, f x i⟫ = 0) ∧ joCurvature F (X x, N x) (f x) (fun i => A x (f x i)) = 0)
    (a : E3) {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (htφ : tsupport φ ⊆ ball 0 r) :
    (∫ x in ball 0 r, joArea X x * ∑ i, D φ x (b i) * joP F (X x, N x) (joDual X i x) (A x a)) =
      ∫ x in ball 0 r, joArea X x * φ x *
        (joQ F (X x, N x) (f x) (fun i => A x (f x i)) * ⟪a, N x⟫ -
          joR F (X x, N x) (f x) (fun i => A x (f x i)) a) := by
  let G := fun j x => joWeight X a φ j x * joH F (X x, N x)
  let U := fun j i x => joWeight X a φ j x • joP F (X x, N x) (joDual X i x)
  have hc' x hx := jo_fields_smooth (hc x hx) (hi x hx) (ht x hx) (hN x hx) (hg x hx)
  have hw x hx := jo_weight_smooth (hc x hx) (hi x hx) (ht x hx) a hφ
  have hp := jo_translate_integrable hc hi hN hn ht hg (fun x hx => (hs x hx).1)
    (fun x hx => (hs x hx).2.2.1) a hφ
  refine jo_commute_sum (U := U) (G := G) ?_ ?_ hN hp ?_
  · intro j i
    have hu : tsupport (U j i) ⊆ tsupport φ := by
      refine closure_mono fun x hx h => hx ?_
      simp [U, joWeight, h]
    exact ⟨fun x hx => (hw x hx j).smul ((hc' x hx).2 i),
      hcφ.of_isClosed_subset (isClosed_tsupport _) hu, hu.trans htφ⟩
  · intro j
    have hv : tsupport (G j) ⊆ tsupport φ := by
      refine closure_mono fun x hx h => hx ?_
      simp [G, joWeight, h]
    exact ⟨fun x hx => (hw x hx j).mul (hc' x hx).1,
      hcφ.of_isClosed_subset (isClosed_tsupport _) hv, hv.trans htφ⟩
  · intro x hx
    obtain ⟨hT, hA, hz, hf, htf, hS⟩ := hs x hx
    have h := ball_subset_closedBall hx
    have he := isOpen_ball.eventually_mem hx
    exact jo_translate_point (hc x h) (he.mono fun y hy => hi y (ball_subset_closedBall hy))
      (hN x h) (hn x h) (he.mono fun y hy => ht y (ball_subset_closedBall hy)) (hg x h)
      (hh x hx) hT hA hz hf htf hS a hφ

end RemovableSingularityLean.LocalGeometry
