/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapChart
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Ambient tangential gradients in surface coordinates

§2. The affine inverse extends a differentiable
coordinate function to an ambient function near the surface. The chain
rule fixes the derivative on tangent directions, independently of the
choice of derivative in the normal direction.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace InnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {S : Set Space} {s : Set Plane} {X : Plane → Space} {x : Plane}
  {P : Space →L[ℝ] Plane} {p n : Space} {i : Plane →ₗᵢ[ℝ] Space}
  {e : Plane ≃L[ℝ] Plane} {f : Space → ℝ}

/-- The tangential gradient for a unit surface normal. Project the Riesz
representative of the relative differential onto the normal's complement. -/
@[expose] noncomputable def gapTangentialGradient (S : Set Space) (n : Space)
    (f : Space → ℝ) (y : Space) : Space :=
  gradientWithin f S y - ⟪n, gradientWithin f S y⟫ • n

/-- Reversing the orientation leaves the tangential gradient unchanged. -/
theorem gapTangentialGradient_neg (S : Set Space) (n : Space) (f : Space → ℝ) (y : Space) :
    gapTangentialGradient S (-n) f y = gapTangentialGradient S n f y := by
  simp only [gapTangentialGradient, inner_neg_left, neg_smul, smul_neg, neg_neg]

/-- The orthonormal frame fills the plane perpendicular to the normal. -/
theorem gap_frame_range (hn : ‖n‖ = 1) (hi : ∀ v, ⟪n, i v⟫ = 0) :
    i.toContinuousLinearMap.range = (ℝ ∙ n)ᗮ := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hi v)
  · let : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    have hn0 : n ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
    exact (LinearMap.finrank_range_of_inj (f := i.toLinearMap) i.injective).trans
      (finrank_euclideanSpace_fin.trans
        (Submodule.finrank_orthogonal_span_singleton hn0).symm)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Space → V}

/-- The affine inverse supplies differentiability relative to the surface
from differentiability in coordinates at the point. -/
theorem differentiableWithinAt_gap_chart (hx : x ∈ s) (hX : MapsTo X s S)
    (hP : ∀ u ∈ s, P (X u - p) = u) (hcov : X '' s ∈ 𝓝[S] (X x))
    (hg : DifferentiableAt ℝ (g ∘ X) x) :
    DifferentiableWithinAt ℝ g S (X x) := by
  let Q := fun y => P (y - p)
  have hQ : DifferentiableAt ℝ Q (X x) :=
    P.differentiableAt.comp _ (differentiableAt_id.sub_const _)
  have hg' : DifferentiableAt ℝ (g ∘ X) (Q (X x)) := by
    rwa [show Q (X x) = x from hP _ hx]
  refine (hg'.comp (X x) hQ).differentiableWithinAt.congr_of_eventuallyEq_of_mem ?_ (hX hx)
  filter_upwards [hcov] with y hy
  obtain ⟨u, hu, rfl⟩ := hy
  simp only [Function.comp_apply, Q, hP _ hu]

/-- Every surface derivative agrees on tangent vectors with the coordinate
derivative composed with the inverse frame change. -/
theorem fderivWithin_gap_chart (hs : IsOpen s) (hx : x ∈ s) (hX : MapsTo X s S)
    (hP : ∀ u ∈ s, P (X u - p) = u) (hcov : X '' s ∈ 𝓝[S] (X x))
    (hdX : HasFDerivAt X (i.toContinuousLinearMap.comp e.toContinuousLinearMap) x)
    (hg : DifferentiableAt ℝ (g ∘ X) x) (v : Plane) :
    fderivWithin ℝ g S (X x) (i v) = fderiv ℝ (g ∘ X) x (e.symm v) := by
  have hd := differentiableWithinAt_gap_chart hx hX hP hcov hg
  have hc := hd.hasFDerivWithinAt.comp_hasFDerivAt x hdX
    ((hs.eventually_mem hx).mono fun _ hu => hX hu)
  rw [hc.fderiv]
  change _ = fderivWithin ℝ g S (X x) (i (e (e.symm v)))
  rw [e.apply_symm_apply]

/-- In a surface chart the tangential gradient is exactly the raised
coordinate differential expressed in the ambient orthonormal frame. -/
theorem gapTangentialGradient_chart (hs : IsOpen s) (hx : x ∈ s) (hX : MapsTo X s S)
    (hP : ∀ u ∈ s, P (X u - p) = u) (hcov : X '' s ∈ 𝓝[S] (X x))
    (hdX : HasFDerivAt X (i.toContinuousLinearMap.comp e.toContinuousLinearMap) x)
    (hn : ‖n‖ = 1) (hi : ∀ v, ⟪n, i v⟫ = 0)
    (hf : DifferentiableAt ℝ (f ∘ X) x) :
    gapTangentialGradient S n f (X x) = i (gapRaise e.symm (fderiv ℝ (f ∘ X) x)) := by
  have hm : gapTangentialGradient S n f (X x) ∈ i.toContinuousLinearMap.range := by
    rw [gap_frame_range hn hi, Submodule.mem_orthogonal_singleton_iff_inner_right,
      gapTangentialGradient, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hn, one_pow, mul_one, sub_self]
  obtain ⟨w, hw⟩ := hm
  change i w = _ at hw
  rw [← hw]
  apply congrArg i
  apply ext_inner_right ℝ
  intro v
  rw [← i.inner_map_map w v, hw, gapTangentialGradient, inner_sub_left, real_inner_smul_left,
    hi v, mul_zero, sub_zero, inner_gradientWithin_left, inner_gapRaise]
  exact fderivWithin_gap_chart hs hx hX hP hcov hdX hf v

end RemovableSingularityLean.LocalGeometry
