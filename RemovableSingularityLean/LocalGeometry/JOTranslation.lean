/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOPatch
public import RemovableSingularityLean.LocalGeometry.JOTranslate

/-!
# Translation identity on a stationary surface

§2. The frame and shape can be chosen once on the disk
before the translation vector and the test. The differential of the
normal component of the translation is paired with the reciprocal
frame in the weak identity.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

open MeasureTheory
open FiniteGenus
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₂" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {X N : Plane → E3} {p : Plane} {n : E3}
variable {S : Set E3} {φ : Plane → E3}
local notation "Ω" => ball (0 : E3) 1
variable {F : E3 → E3 → ℝ} {l : ℝ}

/-- Weak translation equation for the actual surface normal, in
every interior C² immersion patch of the stationary surface. -/
theorem jo_stationary_translation {r : ℝ}
    (hl : 0 < l) (hb : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hg : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hs : embedded_surface S) (hstat : stationary F S (Ω \ {0}))
    (hpos : ∀ x ∈ closedBall 0 r, X x ∈ Ω)
    (hx : ∀ x ∈ ball 0 r, X x ∈ S)
    (hc : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 2 X x)
    (hi : ∀ x ∈ closedBall 0 r, Function.Injective (D X x))
    (hN : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 1 N x)
    (hn : ∀ x ∈ closedBall 0 r, ‖N x‖ = 1)
    (ht : ∀ x ∈ closedBall 0 r, ∀ v, ⟪N x, D X x v⟫ = 0) :
    ∃ (A : Plane → E3 →L[ℝ] E3) (f : Plane → Fin 2 → E3),
      (∀ x ∈ ball 0 r,
        (∀ i, A x (D X x (b₂ i)) = D N x (b₂ i)) ∧
        (∀ v w, ⟪A x v, w⟫ = ⟪v, A x w⟫) ∧ A x (N x) = 0 ∧
        Orthonormal ℝ (f x) ∧ (∀ i, ⟪N x, f x i⟫ = 0) ∧
        joCurvature F (X x,N x) (f x) (fun i => A x (f x i)) = 0) ∧
      ∀ a : E3,
        (∀ x ∈ ball 0 r, ⟪A x a, N x⟫ = 0 ∧
          ∀ i, D (fun y => ⟪a, N y⟫) x (b₂ i) = ⟪A x a, D X x (b₂ i)⟫) ∧
        ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 r →
          (∫ x in ball 0 r, joArea X x * ∑ i,
            D φ x (b₂ i) * joP F (X x,N x) (joDual X i x) (A x a)) =
          ∫ x in ball 0 r, joArea X x * φ x *
            (joQ F (X x,N x) (f x) (fun i => A x (f x i)) * ⟪a, N x⟫ -
              joR F (X x,N x) (f x) (fun i => A x (f x i)) a) := by
  obtain ⟨A, f, h⟩ := jo_patch_fields hl hb hh hg hs hstat hpos hx hc hi hN hn ht
  refine ⟨A, f, h, fun a => ⟨?_, ?_⟩⟩
  · intro x hy
    obtain ⟨hT, hA, hz, _⟩ := h x hy
    exact jo_translate_gradient (hN x (ball_subset_closedBall hy)) hT hA hz a
  · intro φ hφ hk htφ
    exact jo_translation hc hi hN hn (fun x hy i => ht x hy (b₂ i))
      (fun x hy => hg _ (hpos x hy) _ (norm_ne_zero_iff.mp ((hn x hy).trans_ne one_ne_zero)))
      (fun x hy => (isOpen_ball.eventually_mem (hpos x (ball_subset_closedBall hy))).mono
        fun _ h' => hh _ h') h a hφ hk htφ

end RemovableSingularityLean.LocalGeometry
