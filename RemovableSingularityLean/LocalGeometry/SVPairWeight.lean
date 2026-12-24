/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVPairWeightPoint
import RemovableSingularityLean.LocalGeometry.SVWeightedIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Weighted classical Jacobi pairing on a patch

§2. The surface gradient of the localization weight
contributes a bilinear correction. Only this weight is required
to have compact support in the chart.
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
local notation "ρ" => joArea X

open MeasureTheory
variable {A : Plane → E3 →L[ℝ] E3} {f : Plane → Fin 2 → E3} {r : ℝ}
local notation "Disk" => ball (0 : Plane) r
local notation "K" => closedBall (0 : Plane) r

/-- Pair the Jacobi operator with a localized C² speed, retaining the
derivative of its scalar weight. The complete integrand is integrable. -/
theorem sv_pair_weight
    (hc : ∀ x ∈ K, ContDiffAt ℝ 2 X x)
    (hi : ∀ x ∈ K, Function.Injective (D X x))
    (hN : ∀ x ∈ K, ContDiffAt ℝ 1 N x)
    (hn : ∀ x ∈ K, ‖N x‖ = 1)
    (ht : ∀ x ∈ K, ∀ v, ⟪N x, D X x v⟫ = 0)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    (hh : ∀ x ∈ Disk, ∀ᶠ y in 𝓝 (X x), ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hshape : ∀ x ∈ Disk, (∀ i, A x (D X x (b i)) = D N x (b i)) ∧
      (∀ v w, ⟪A x v, w⟫ = ⟪v, A x w⟫) ∧ A x (N x) = 0 ∧ Orthonormal ℝ (f x) ∧
      (∀ i, ⟪N x, f x i⟫ = 0) ∧ joCurvature F (X x,N x) (f x) (fun i => A x (f x i)) = 0)
    (hu : ∀ x ∈ K, ContDiffAt ℝ 2 u x) (w : Plane → ℝ)
    (hw : ∀ x ∈ K, ContDiffAt ℝ 1 w x) (hk : HasCompactSupport w) (htw : tsupport w ⊆ Disk) :
    let R := fun x => w x * (svForm F X N A f u x +
      ρ x * u x * joJacobi F (Z x) (f x) (fun i => A x (f x i)) (u x) (svGrad X u x)
        (fun i => svHess X N u x (f x i))) +
      ρ x * u x * joP F (Z x) (svGrad X u x) (svGrad X w x)
    IntegrableOn R Disk ∧ (∫ x in Disk, R x) = 0 := by
  intro R
  let G := fun j => w * svWeight X u (svPairFlux F X N u) j
  let V := fun (_ _ : Fin 2) (_ : Plane) => (0 : E3 →L[ℝ] ℝ)
  have ht' x hx i := ht x hx (b i)
  refine sv_weighted_divergence (V := V) (G := G) ?_ ?_ hN ?_
  · intro j i
    have hv : tsupport (V j i) ⊆ tsupport w := by
      refine closure_mono fun x hx _ => hx rfl
    exact ⟨fun _ _ => contDiffAt_const, hk.of_isClosed_subset (isClosed_tsupport _) hv, hv.trans htw⟩
  · intro j
    have hv : tsupport (G j) ⊆ tsupport w := by
      refine closure_mono fun x hx h => hx ?_
      simp [G, h]
    refine ⟨?_, hk.of_isClosed_subset (isClosed_tsupport _) hv, hv.trans htw⟩
    exact fun x hx => (hw x hx).mul
      (sv_pair_weight_smooth (hc x hx) (hi x hx) (hN x hx) (ht' x hx) (hg x hx) (hu x hx) j)
  · intro x hx
    obtain ⟨hT, -, -, hf, htf, -⟩ := hshape x hx
    have h := ball_subset_closedBall hx
    have hd := isOpen_ball.eventually_mem hx
    simp only [V, fderiv_fun_const, Pi.zero_apply, zero_apply,
      sub_self, Finset.sum_const_zero, add_zero]
    exact sv_pair_weight_point (hc x h) (hd.mono fun y hy => hi y (ball_subset_closedBall hy))
      (hN x h) (hn x h) (hd.mono fun y hy => ht' y (ball_subset_closedBall hy))
      (hg x h) (hh x hx).self_of_nhds hT hf htf (hu x h) (hw x h)

end RemovableSingularityLean.LocalGeometry
