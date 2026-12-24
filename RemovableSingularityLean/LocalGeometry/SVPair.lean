/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVPairPoint
import RemovableSingularityLean.LocalGeometry.SVLipContinuous
import RemovableSingularityLean.LocalGeometry.JOAreaCommuteSum

/-!
# Classical Jacobi pairing on a patch

§2. For a twice differentiable speed with compact
support, the normal form is the negative pairing with the
classical Jacobi operator. Both use chart area measure.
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
variable {A : Plane → E3 →L[ℝ] E3} {f : Plane → Fin 2 → E3} {r : ℝ}
local notation "Disk" => ball (0 : Plane) r
local notation "K" => closedBall (0 : Plane) r

/-- Pair the divergence-form Jacobi operator with the test. The
Hessian is computed from its gradient in the same patch. -/
theorem sv_pairing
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
    (hu : ContDiff ℝ 2 u) (hk : HasCompactSupport u) (htu : tsupport u ⊆ Disk) :
    (∫ x in Disk, svForm F X N A f u x) =
      -(∫ x in Disk, ρ x * u x * joJacobi F (Z x) (f x) (fun i => A x (f x i)) (u x)
        (svGrad X u x) (fun i => svHess X N u x (f x i))) := by
  let G := svWeight X u (svPairFlux F X N u)
  let V := fun (_ _ : Fin 2) (_ : Plane) => (0 : E3 →L[ℝ] ℝ)
  have ht' x hx i := ht x hx (b i)
  have hu' : ContDiff ℝ 1 u := hu.of_le (by decide)
  have hint : IntegrableOn (svForm F X N A f u) Disk := by
    have hs : Function.support (svForm F X N A f u) ⊆ tsupport u := by
      intro x hx
      by_contra he
      apply hx
      simp [svForm, svGrad, fderiv_of_notMem_tsupport ℝ he, image_eq_zero_of_notMem_tsupport he]
    apply Integrable.integrableOn
    apply (integrableOn_iff_integrable_of_support_subset hs).mp
    have h (y) (hy : y ∈ tsupport u) := ball_subset_closedBall (htu hy)
    refine ContinuousOn.integrableOn_compact hk ?_
    refine svForm_continuous (fun y hy => hc y (h y hy)) (fun y hy => hi y (h y hy))
      (fun y hy => hN y (h y hy)) (fun y hy => hn y (h y hy))
      (fun y hy => ht' y (h y hy)) (fun y hy => hg y (h y hy)) ?_ hu'
    intro y hy
    obtain ⟨hT, hA, hz, hf, he, -⟩ := hshape y (htu hy)
    exact ⟨hT, hA, hz, hf, he⟩
  rw [← neg_eq_iff_eq_neg, ← integral_neg]
  refine jo_commute_sum (U := V) (G := G) ?_ ?_ hN hint.neg ?_
  · intro j i
    have hv : tsupport (V j i) ⊆ tsupport u := by
      refine closure_mono fun x hx _ => hx rfl
    exact ⟨fun _ _ => contDiffAt_const, hk.of_isClosed_subset (isClosed_tsupport _) hv, hv.trans htu⟩
  · intro j
    have hv : tsupport (G j) ⊆ tsupport u := by
      refine closure_mono fun x hx h => hx ?_
      simp [G, svWeight, h]
    refine ⟨?_, hk.of_isClosed_subset (isClosed_tsupport _) hv, hv.trans htu⟩
    exact fun x hx => sv_weight_smooth (hc x hx) (hi x hx) (ht' x hx)
      hu'.contDiffAt (sv_pair_flux_smooth (hc x hx) (hi x hx) (hN x hx) (ht' x hx) (hg x hx) hu) j
  · intro x hx
    obtain ⟨hT, -, -, hf, htf, -⟩ := hshape x hx
    have h := ball_subset_closedBall hx
    have hd := isOpen_ball.eventually_mem hx
    simp only [V, fderiv_fun_const, Pi.zero_apply, zero_apply,
      sub_self, Finset.sum_const_zero, add_zero]
    exact sv_pair_point (hc x h) (hd.mono fun y hy => hi y (ball_subset_closedBall hy))
      (hN x h) (hn x h) (hd.mono fun y hy => ht' y (ball_subset_closedBall hy))
      (hg x h) (hh x hx).self_of_nhds hT hf htf hu

end RemovableSingularityLean.LocalGeometry
