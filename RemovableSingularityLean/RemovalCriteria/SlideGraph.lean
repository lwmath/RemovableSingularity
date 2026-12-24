/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.StrongEquation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph equation and the leaf operator

§2 and §3. For the defining function D = z − v(y)
the area vector is its ambient gradient. Extend the horizontal flux
vertically by evaluating the anisotropic normal on the graph. The derivative
in the axial direction vanishes, so the trace is the horizontal divergence.
Euler's identity then identifies the graph equation with vanishing of the
operator in the sliding argument.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {x n w : E} {G : E → E → ℝ} {D : E → ℝ}

/-- Vertical extension of the flux in the disk's graph equation. -/
@[expose] noncomputable def graphFlux (G : E → E → ℝ) (D : E → ℝ) (w y : E) : E :=
  -cahnHoffman G (gradient D) (leafPoint D w y)

/-- Divergence form of the graph equation at the point x on the graph.
The vertical component of the extended flux has zero vertical derivative. -/
@[expose] def graphEquationAt (G : E → E → ℝ) (D : E → ℝ) (w x : E) : Prop :=
  ambientDiv (graphFlux G D w) x = fderiv ℝ (fun y => G y (gradient D x)) x w

/-- In a frame ending in the axis w, only the horizontal entries contribute
to the divergence in the graph equation. -/
theorem graphFlux_div_horizontal
    (ht : ∀ y : E, ∀ t : ℝ, D (y + t • w) = D y + t)
    (b : OrthonormalBasis (Fin 3) ℝ E) (hw : b 2 = w) :
    ambientDiv (graphFlux G D w) x =
      ⟪b 0, fderiv ℝ (graphFlux G D w) x (b 0)⟫ +
      ⟪b 1, fderiv ℝ (graphFlux G D w) x (b 1)⟫ := by
  let Y := graphFlux G D w
  have hz : fderiv ℝ Y x w = 0 := by
    by_cases hd : DifferentiableAt ℝ Y x
    · have h : HasDerivAt (fun t : ℝ => Y (x + t • w)) (fderiv ℝ Y x w) 0 :=
        hd.hasFDerivAt.hasLineDerivAt w
      have he (t : ℝ) : leafPoint D w (x + t • w) = leafPoint D w x := by
        unfold leafPoint
        rw [ht, add_assoc, ← add_smul, show t + -(D x + t) = -D x by ring]
      simp only [Y, graphFlux, he] at h
      exact h.unique (hasDerivAt_const _ _)
    · rw [fderiv_zero_of_not_differentiableAt hd, zero_apply]
  have hdiv := ((fderiv ℝ Y x).toLinearMap.trace_eq_sum_inner b₃).symm.trans
    ((fderiv ℝ Y x).toLinearMap.trace_eq_sum_inner b)
  rw [Fin.sum_univ_three (f := fun i => ⟪b i, (fderiv ℝ Y x).toLinearMap (b i)⟫), hw] at hdiv
  simp only [coe_coe, hz, inner_zero_right, add_zero] at hdiv
  exact hdiv

private theorem smooth_graph_normal (hc : ContDiffAt ℝ 2 D x) :
    ContDiffAt ℝ 1 (gradient D) x :=
  (toDual ℝ E).symm.contDiff.contDiffAt.comp x (hc.fderiv_right (by norm_num))

private theorem smooth_graph_field (hg : ContDiffAt ℝ 2 (Function.uncurry G) (x, gradient D x))
    (hc : ContDiffAt ℝ 2 D x) : ContDiffAt ℝ 1 (cahnHoffman G (gradient D)) x := by
  have ha : ContDiffAt ℝ 2 (Function.uncurry G) (x, gradient D x) := hg
  have h : ContDiffAt ℝ 1 (fun y => fderiv ℝ (G y) (gradient D y)) x :=
    ha.fderiv (smooth_graph_normal hc) (by norm_num)
  exact (toDual ℝ E).symm.contDiff.contDiffAt.comp x h

/-- The derivative of the projection to the graph is I − w ⊗ Dℓ.
Taking the trace and applying the differentiated Euler identity gives
the right hand side of the graph equation. -/
theorem graphFlux_div
    (hh : ∀ᶠ y in 𝓝 x, ∀ (z : E) (t : ℝ), G y (t • z) = |t| * G y z)
    (hg : ContDiffAt ℝ 2 (Function.uncurry G) (x, gradient D x))
    (hc : ContDiffAt ℝ 2 D x) (hz : D x = 0) :
    ambientDiv (graphFlux G D w) x =
      fderiv ℝ (fun y => G y (gradient D x)) x w -
        ambientDiv (cahnHoffman G (gradient D)) x := by
  let Y := cahnHoffman G (gradient D)
  let A := fderiv ℝ Y x
  have hp : leafPoint D w x = x := by simp only [leafPoint, hz, neg_zero, zero_smul, add_zero]
  have hA : HasFDerivAt Y A (leafPoint D w x) := by
    rw [hp]
    exact ((smooth_graph_field hg hc).differentiableAt one_ne_zero).hasFDerivAt
  have hD := (hc.differentiableAt (by norm_num)).hasFDerivAt
  have hL : HasFDerivAt (leafPoint D w)
      (ContinuousLinearMap.id ℝ E + (-fderiv ℝ D x).smulRight w) x :=
    (hasFDerivAt_id x).add (hD.neg.smul_const w)
  have he (v : E) :
      fderiv ℝ (graphFlux G D w) x v = (fderiv ℝ D x v) • (A w) - A v := by
    change fderiv ℝ (-(Y ∘ leafPoint D w)) x v = _
    rw [(hA.comp x hL).neg.fderiv]
    simp only [neg_apply, ContinuousLinearMap.comp_apply, add_apply, id_apply,
      smulRight_apply, map_sub, map_smul, neg_smul, ← sub_eq_add_neg, neg_sub]
  have hsum : ∑ i, fderiv ℝ D x (b₃ i) * ⟪b₃ i, A w⟫ = fderiv ℝ D x (A w) := by
    conv => rhs; rw [← (b₃).sum_repr' (A w), map_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [← cahnHoffman_derivative hh hg (smooth_graph_normal hc) w, inner_gradient_left]
  simp only [ambientDiv, he, inner_sub_right, real_inner_smul_right,
    Finset.sum_sub_distrib, hsum]
  rfl

private theorem gradient_scaled_homogeneous {f : E → ℝ}
    (hh : ∀ (z : E) (t : ℝ), f (t • z) = |t| * f z)
    (n : E) (s : ℝ) :
    s • gradient f (s • n) = |s| • gradient f n := by
  apply (toDual ℝ E).injective
  rw [map_smul, map_smul, toDual_gradient, toDual_gradient, ← fderiv_comp_smul]
  have he : (fun y => f (s • y)) = |s| • f := by
    funext y
    rw [hh]
    rfl
  rw [he, fderiv_const_smul_field, Pi.smul_apply]

private theorem gradient_pointwise_smul (D : E → ℝ) (s : ℝ) (y : E) :
    gradient (s • D) y = s • gradient D y := by
  rw [gradient, fderiv_const_smul_field, Pi.smul_apply, map_smul]
  rfl

private theorem graph_scaled_div_zero
    (hh : ∀ᶠ y in 𝓝 x, ∀ (z : E) (t : ℝ), G y (t • z) = |t| * G y z)
    (hd : ambientDiv (cahnHoffman G (gradient D)) x = 0)
    {s : ℝ} (hs : s ≠ 0) :
    ambientDiv (cahnHoffman G (gradient (s • D))) x = 0 := by
  have he : s • cahnHoffman G (gradient (s • D)) =ᶠ[𝓝 x] |s| • cahnHoffman G (gradient D) := by
    filter_upwards [hh] with y hy
    rw [Pi.smul_apply, Pi.smul_apply, cahnHoffman, cahnHoffman, gradient_pointwise_smul]
    exact gradient_scaled_homogeneous hy _ _
  have hdiv (a : ℝ) (Y : E → E) : ambientDiv (a • Y) x = a * ambientDiv Y x := by
    simp only [ambientDiv, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
      real_inner_smul_right, Finset.mul_sum]
  apply (mul_left_cancel₀ hs)
  rw [mul_zero, ← hdiv, show ambientDiv (s • cahnHoffman G (gradient (s • D))) x =
    ambientDiv (|s| • cahnHoffman G (gradient D)) x from by rw [ambientDiv, he.fderiv_eq]; rfl,
    hdiv, hd, mul_zero]

private theorem leafOperator_zero_of_scaled_div {s : ℝ} (hs : s ≠ 0)
    (hg : ContDiffAt ℝ 2 (Function.uncurry G) (x, s • gradient D x))
    (hc : ContDiffAt ℝ 2 D x) (hu : ‖s • gradient D x‖ = 1)
    (hd : ambientDiv (cahnHoffman G (gradient (s • D))) x = 0) :
    leafOperator G D x (s • gradient D x) = 0 := by
  rw [← gradient_pointwise_smul] at hg
  rw [cahnHoffman_gradient_div hg (hc.const_smul s), gradient_pointwise_smul] at hd
  let P := fderiv ℝ (fderiv ℝ (G x)) (s • gradient D x)
  have he : ambientPair P (fderiv ℝ (fderiv ℝ (s • D)) x) =
      s * ambientPair P (fderiv ℝ (fderiv ℝ D) x) := by
    rw [fderiv_const_smul_field]
    erw [fderiv_const_smul_field (f := fderiv ℝ D) s]
    simp only [ambientPair, Pi.smul_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he] at hd
  have hn : s * fderiv ℝ D x (s • gradient D x) = 1 := by
    rw [← inner_gradient_left, ← real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow]
  apply mul_left_cancel₀ hs
  rw [leafOperator, mul_zero, mul_add, mul_left_comm s (mixedNormalTrace _ _ _), hn, mul_one,
    add_comm]
  exact hd

/-- Both choices of orientation solve the same equation. Only the original
integrand near the contact point is used in changing orientation. -/
theorem leafOperator_zero_signed_of_graphEquationAt
    (hh : ∀ᶠ y in 𝓝 x, ∀ (z : E) (t : ℝ), G y (t • z) = |t| * G y z)
    (hg : ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (x, z))
    (ht : ∀ y : E, ∀ t : ℝ, D (y + t • w) = D y + t)
    (hc : ContDiffAt ℝ 2 D x) (hz : D x = 0) (he : graphEquationAt G D w x)
    (hn : n = leafNormal D x ∨ n = -leafNormal D x) :
    leafOperator G D x n = 0 := by
  have hne : gradient D x ≠ 0 := by
    have h := leaf_axial_derivative ht (hc.differentiableAt (by norm_num))
    intro he
    rw [← inner_gradient_left, he, inner_zero_left] at h
    exact zero_ne_one h
  have hnorm : ‖leafNormal D x‖ = 1 := NormedSpace.norm_normalize hne
  have hn' : ‖n‖ = 1 := by
    rcases hn with rfl | rfl
    · exact hnorm
    · rw [norm_neg, hnorm]
  have hs : ∃ s : ℝ, s ≠ 0 ∧ n = s • gradient D x := by
    have h := inv_ne_zero (norm_ne_zero_iff.mpr hne)
    rcases hn with rfl | rfl
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, neg_ne_zero.mpr h, (neg_smul _ _).symm⟩
  have hd : ambientDiv (cahnHoffman G (gradient D)) x = 0 := by
    rw [graphEquationAt, graphFlux_div hh (hg _ hne) hc hz] at he
    exact sub_eq_self.mp he
  obtain ⟨s, hs', rfl⟩ := hs
  exact leafOperator_zero_of_scaled_div hs' (hg _ (norm_ne_zero_iff.mp
    (hn'.trans_ne one_ne_zero))) hc hn' (graph_scaled_div_zero hh hd hs')

/-- The upward graph normal in the pointwise contact equation. -/
theorem leafOperator_zero_of_graphEquationAt
    (hh : ∀ᶠ y in 𝓝 x, ∀ (z : E) (t : ℝ), G y (t • z) = |t| * G y z)
    (hg : ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (x, z))
    (ht : ∀ y : E, ∀ t : ℝ, D (y + t • w) = D y + t)
    (hc : ContDiffAt ℝ 2 D x) (hz : D x = 0) (he : graphEquationAt G D w x) :
    leafOperator G D x (leafNormal D x) = 0 :=
  leafOperator_zero_signed_of_graphEquationAt hh hg ht hc hz he (.inl rfl)

/-- The Lagrangian of §2 and its partial derivatives at the
actual graph jet. The graphing function is extended by constant values on
vertical lines before taking its Euclidean gradient. -/
theorem graphFlux_graph_partials {v : E → ℝ} (hw : ‖w‖ = 1)
    (hc : DifferentiableAt ℝ (graphHeight w v) x) (hz : graphHeight w v x = 0)
    (hg : DifferentiableAt ℝ (Function.uncurry G) (x, gradient (graphHeight w v) x)) :
    let y := x - ⟪w, x⟫ • w
    let u := fun q => v (q - ⟪w, q⟫ • w)
    let ξ := gradient u x
    let L := fun (z : ℝ) (p : E) => G (y + z • w) (w - p)
    ⟪w, ξ⟫ = 0 ∧ w - ξ = gradient (graphHeight w v) x ∧
    (∀ a, fderiv ℝ (L (u x)) ξ a = ⟪graphFlux G (graphHeight w v) w x, a⟫) ∧
    deriv (fun z => L z ξ) (u x) = fderiv ℝ (fun q => G q (gradient (graphHeight w v) x)) x w := by
  intro y u ξ L
  let D := graphHeight w v
  have he : u = (innerSL ℝ w) - D := by
    funext q
    change v _ = ⟪w, q⟫ - (⟪w, q⟫ - v _)
    rw [sub_sub_cancel]
  have hξ : w - ξ = gradient D x := by
    have hu := ((innerSL ℝ w).hasFDerivAt.sub hc.hasFDerivAt).fderiv
    apply (toDual ℝ E).injective
    rw [map_sub, show ξ = gradient u x from rfl, toDual_gradient, toDual_gradient,
      he, hu, show (toDual ℝ E) w = innerSL ℝ w from rfl, sub_sub_cancel]
  have hy : y + u x • w = x := by
    have hu : ⟪w, x⟫ = u x := sub_eq_zero.mp hz
    unfold y
    rw [hu, sub_add_cancel]
  have hp : leafPoint D w x = x := by simp only [leafPoint, D, hz, neg_zero, zero_smul, add_zero]
  have hv : fderiv ℝ D x w = 1 := leaf_axial_derivative (graphHeight_translate hw v) hc
  rw [← inner_gradient_left, ← hξ, inner_sub_left, real_inner_self_eq_norm_sq, hw, one_pow] at hv
  refine ⟨by rw [real_inner_comm]; linarith only [hv], hξ, ?_, ?_⟩
  · intro a
    have hG : DifferentiableAt ℝ (G x) (w - ξ) := by
      rw [hξ]
      exact hg.comp (f := fun z => (x, z)) _
        ((differentiableAt_const _).prodMk differentiableAt_id)
    have h := hG.hasFDerivAt.comp ξ ((hasFDerivAt_id ξ).const_sub w)
    change fderiv ℝ (fun p => G (y + u x • w) (w - p)) ξ a =
      ⟪-gradient (G (leafPoint D w x)) (gradient D (leafPoint D w x)), a⟫
    rw [hy, hp, inner_neg_left, inner_gradient_left]
    change fderiv ℝ (G x ∘ fun p => w - p) ξ a = _
    rw [h.fderiv, ContinuousLinearMap.comp_apply, neg_apply, id_apply, map_neg, hξ]
  · have hG : DifferentiableAt ℝ (fun q => G q (w - ξ)) (y + u x • w) := by
      rw [hξ, hy]
      exact hg.comp (f := fun q => (q, gradient D x)) _ (differentiableAt_id.prodMk
        (differentiableAt_const _))
    have h := hG.hasFDerivAt.comp_hasDerivAt (u x)
      (((hasDerivAt_id' (u x)).smul_const w).const_add y)
    rw [Function.comp_def, hy, hξ, one_smul] at h
    unfold L
    rw [hξ]
    exact h.deriv

end RemovableSingularityLean.RemovalCriteria
