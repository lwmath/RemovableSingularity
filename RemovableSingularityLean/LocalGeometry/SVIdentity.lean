/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVFlux
public import RemovableSingularityLean.LocalGeometry.SVCof
import RemovableSingularityLean.LocalGeometry.SVExtendDeriv
import RemovableSingularityLean.LocalGeometry.JOAreaCommuteSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-!
# Jacobi quadratic form on a C² patch

§2. Compact support kills the two fluxes. The Newton
term is integrated using the weak mixed derivative identity for
the normal, so the shape need not have classical first derivatives.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

open MeasureTheory
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {x : Plane} {u : Plane → ℝ}
local notation "Z" => (fun y => (X y, N y))
local notation "Y₀" => joDual X
local notation "ρ" => joArea X
variable {S W : Set E3} {Q : E3 → Plane} {r l : ℝ} {Y : E3 → E3}
local notation "Ω" => ball (0 : E3) 1
local notation "U" => ball (0 : Plane) r
local notation "K" => closedBall (0 : Plane) r

private theorem sv_point {A : E3 →L[ℝ] E3} {f : Fin 2 → E3}
    (hc : ContDiffAt ℝ 2 X x) (hi : ∀ᶠ y in 𝓝 x, Function.Injective (D X y))
    (hN : ContDiffAt ℝ 1 N x) (hn : ‖N x‖ = 1)
    (ht : ∀ᶠ y in 𝓝 x, ∀ i, ⟪N y, D X y (b i)⟫ = 0)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    (hh : ∀ᶠ y in 𝓝 (X x), ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hT : ∀ i, A (D X x (b i)) = D N x (b i))
    (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (hz : A (N x) = 0)
    (hf : Orthonormal ℝ f) (htf : ∀ i, ⟪N x, f i⟫ = 0)
    (hS : joCurvature F (X x,N x) f (fun i => A (f i)) = 0)
    (hu : ContDiff ℝ 1 u) (hY : ContDiff ℝ 1 Y)
    (he : ∀ᶠ y in 𝓝 x, Y (X y) = u y • N y) :
    (∑ j, D (svWeight X (u * u) (svC F ∘ Z) j) x (b j)) +
      svNewton X N (u * u) (svB F ∘ Z) x =
      ρ x * (joP F (Z x) (svGrad X u x) (svGrad X u x) -
        joQ F (Z x) f (fun i => A (f i)) * u x ^ 2) -
      ρ x * secondVariationDensity F Y (X x) (N x) := by
  obtain ⟨hg', hd⟩ := sv_extend_deriv hc hi.self_of_nhds hN hn ht.self_of_nhds hT hu hY he
  have h := sv_second_variation hg hh.self_of_nhds hn hf htf hA hz hg' he.self_of_nhds hd
  rw [sv_flux hc hi hN hn ht hg hh hT hA hz hf htf hS hu, h]
  simp only [svB, svC, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  ring

variable {A : Plane → E3 →L[ℝ] E3} {f : Plane → Fin 2 → E3}

/-- The normal ambient Hessian integrates to the Jacobi form. The
integrability input is supplied by the actual flow on a surface window. -/
theorem sv_integral
    (hc : ∀ x ∈ K, ContDiffAt ℝ 2 X x)
    (hi : ∀ x ∈ K, Function.Injective (D X x))
    (hN : ∀ x ∈ K, ContDiffAt ℝ 1 N x)
    (hn : ∀ x ∈ K, ‖N x‖ = 1)
    (ht : ∀ x ∈ K, ∀ v, ⟪N x, D X x v⟫ = 0)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    (hh : ∀ x ∈ U, ∀ᶠ y in 𝓝 (X x), ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hshape : ∀ x ∈ U, (∀ i, A x (D X x (b i)) = D N x (b i)) ∧
      (∀ v w, ⟪A x v, w⟫ = ⟪v, A x w⟫) ∧ A x (N x) = 0 ∧ Orthonormal ℝ (f x) ∧
      (∀ i, ⟪N x, f x i⟫ = 0) ∧ joCurvature F (X x,N x) (f x) (fun i => A x (f x i)) = 0)
    (hu : ContDiff ℝ 1 u) (hk : HasCompactSupport u) (htu : tsupport u ⊆ U)
    (hY : ContDiff ℝ 1 Y) (he : ∀ x ∈ U, Y (X x) = u x • N x)
    (hint : IntegrableOn (fun x => ρ x * secondVariationDensity F Y (X x) (N x)) U) :
    (∫ x in U, ρ x * secondVariationDensity F Y (X x) (N x)) =
      ∫ x in U, svForm F X N A f u x := by
  let G := svWeight X (u * u) (svC F ∘ Z)
  let V := svNewtonTest X (u * u) (svB F ∘ Z)
  have hc' (x) (hx : x ∈ K) : ContDiffAt ℝ 1 Z x :=
    ((hc x hx).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).prodMk (hN x hx)
  have ht' x hx i := ht x hx (b i)
  refine jo_commute_sum («U» := V) (G := G) ?_ ?_ hN hint ?_
  · intro j i
    have hv : tsupport (V j i) ⊆ tsupport u := by
      refine closure_mono fun x hx h => hx ?_
      simp [V, svNewtonTest, svWeight, h]
    refine ⟨?_, hk.of_isClosed_subset (isClosed_tsupport _) hv, hv.trans htu⟩
    exact fun x hx => sv_newton_smooth (hc x hx) (hi x hx) (ht' x hx)
      (hu.mul hu).contDiffAt ((sv_fields (hg x hx)).1.comp x (hc' x hx)) j i
  · intro j
    have hv : tsupport (G j) ⊆ tsupport u := by
      refine closure_mono fun x hx h => hx ?_
      simp [G, svWeight, h]
    refine ⟨?_, hk.of_isClosed_subset (isClosed_tsupport _) hv, hv.trans htu⟩
    exact fun x hx => sv_weight_smooth (hc x hx) (hi x hx) (ht' x hx)
      (hu.mul hu).contDiffAt ((sv_fields (hg x hx)).2.comp x (hc' x hx)) j
  · intro x hx
    obtain ⟨hT, hA, hz, hf, htf, hS⟩ := hshape x hx
    have h := ball_subset_closedBall hx
    have hd := isOpen_ball.eventually_mem hx
    rw [Finset.sum_add_distrib]
    exact sv_point (hc x h) (hd.mono fun y hy => hi y (ball_subset_closedBall hy))
      (hN x h) (hn x h) (hd.mono fun y hy => ht' y (ball_subset_closedBall hy))
      (hg x h) (hh x hx) hT hA hz hf htf hS hu hY (hd.mono fun y hy => he y hy)

end RemovableSingularityLean.LocalGeometry
