/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOImmersion

/-!
# Stationary data throughout a patch

§2. Choose the shape and an orthonormal
frame at each point. No derivatives of these choices are required
in the weak calculation.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

open FiniteGenus
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₂" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {X N : Plane → E3} {p : Plane} {n : E3}
variable {S : Set E3} {φ : Plane → E3}
local notation "Ω" => ball (0 : E3) 1
variable {F : E3 → E3 → ℝ} {l : ℝ}

/-- The same shape and frame can be used for every translation and test. -/
theorem jo_patch_fields {r : ℝ}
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
      ∀ x ∈ ball 0 r,
        (∀ i, A x (D X x (b₂ i)) = D N x (b₂ i)) ∧
        (∀ v w, ⟪A x v, w⟫ = ⟪v, A x w⟫) ∧ A x (N x) = 0 ∧
        Orthonormal ℝ (f x) ∧ (∀ i, ⟪N x, f x i⟫ = 0) ∧
        joCurvature F (X x,N x) (f x) (fun i => A x (f x i)) = 0 := by
  classical
  have H (x : Plane) : ∃ (A : E3 →L[ℝ] E3) (f : Fin 2 → E3), x ∈ ball 0 r →
      (∀ i, A (D X x (b₂ i)) = D N x (b₂ i)) ∧
      (∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) ∧ A (N x) = 0 ∧
      Orthonormal ℝ f ∧ (∀ i, ⟪N x, f i⟫ = 0) ∧
      joCurvature F (X x,N x) f (fun i => A (f i)) = 0 := by
    by_cases h : x ∈ ball 0 r
    · have h' := ball_subset_closedBall h
      have hm := isOpen_ball.eventually_mem h
      obtain ⟨A, hd, hsym, hz, htr⟩ := jo_patch_shape hl hb hh hg hs hstat (hpos x h')
        (hm.mono hx) (hc x h') (hi x h') ((hN x h').differentiableAt one_ne_zero)
        (hm.mono fun y hy => hn y (ball_subset_closedBall hy))
        (hm.mono fun y hy => ht y (ball_subset_closedBall hy))
      obtain ⟨f, he, hf⟩ := jo_patch_frame (hn x h')
      exact ⟨A, f, fun _ => ⟨hd, hsym, hz, he, hf, htr f he hf⟩⟩
    · exact ⟨0, 0, fun h' => (h h').elim⟩
  choose A f h using H
  exact ⟨A, f, h⟩

end RemovableSingularityLean.LocalGeometry
