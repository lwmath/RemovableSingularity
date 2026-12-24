/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOEndo
public import RemovableSingularityLean.LocalGeometry.JOProjection
public import RemovableSingularityLean.RemovalCriteria.StrongEquation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Stationary curvature in arbitrary regular coordinates

§2. Use the existing localized first variation in normal
coordinates, then pull the second fundamental form back by the
projection. The result uses the actual differential of the patch
normal and holds in every orthonormal tangent frame.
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

private theorem jo_contract {x : E3} {e : Fin 2 → E3}
    (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n, e i⟫ = 0)
    {A : E3 →L[ℝ] E3} (hs : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (hz : A n = 0) :
    (frameHessian (F x) n e * Matrix.of (fun i j => ⟪A (e i), e j⟫)).trace =
      ∑ i, joP F (x, n) (e i) (A (e i)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    frameHessian]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ⟪n, A (e i)⟫ = 0 := by rw [← hs, hz, inner_zero_left]
  have h' := congrArg (joP F (x,n) (e i)) (jo_tangent_expansion hn he ht h)
  simp only [map_sum, map_smul, smul_eq_mul] at h'
  rw [← h']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs (e j), real_inner_comm (A (e i)), mul_comm]
  rfl

theorem jo_patch_shape
    (hl : 0 < l) (hb : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hg : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hs : embedded_surface S) (hstat : stationary F S (Ω \ {0}))
    (hpos : X p ∈ Ω) (hx : ∀ᶠ y in 𝓝 p, X y ∈ S)
    (hc : ContDiffAt ℝ 2 X p) (hi : Function.Injective (D X p))
    (hN : DifferentiableAt ℝ N p) (hn : ∀ᶠ y in 𝓝 p, ‖N y‖ = 1)
    (ht : ∀ᶠ y in 𝓝 p, ∀ v, ⟪N y, D X y v⟫ = 0) :
    ∃ A : E3 →L[ℝ] E3, (∀ i, A (D X p (b₂ i)) = D N p (b₂ i)) ∧
      (∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) ∧ A (N p) = 0 ∧
      ∀ e : Fin 2 → E3, Orthonormal ℝ e → (∀ i, ⟪N p, e i⟫ = 0) →
        joCurvature F (X p, N p) e (fun i => A (e i)) = 0 := by
  obtain ⟨A, hA, hsym, hz⟩ := jo_shape_extension hc hi hN hn ht
  refine ⟨A, fun i => hA _, hsym, hz, ?_⟩
  intro e he he'
  obtain ⟨φ, hφ⟩ := jo_patch_chart hs hx hc hi hn.self_of_nhds ht.self_of_nhds
  obtain ⟨L, hL, hL'⟩ := jo_patch_project hφ hx hc hN ht
  choose v hv using fun i =>
    (jo_patch_range hn.self_of_nhds hi ht.self_of_nhds _).mp (he' i)
  have heq (i j) : D (D φ) 0 (L (v i)) (L (v j)) = (-⟪A (e i), e j⟫) • N p := by
    rw [hL', ← hA, hv, hv]
  have htr := stationary_trace_of_normal_chart hl hb hh
    (fun y hy z hz => (hg y hy z hz).of_le (by decide)) hs hstat hφ hpos
    (fun i => L (v i)) (A := Matrix.of fun i j => ⟪A (e i), e j⟫) he
    (fun i => (hL _).trans (hv i)) heq
  rw [jo_contract hn.self_of_nhds he he' hsym hz] at htr
  unfold joCurvature
  rw [htr]
  exact add_neg_cancel _

end RemovableSingularityLean.LocalGeometry
