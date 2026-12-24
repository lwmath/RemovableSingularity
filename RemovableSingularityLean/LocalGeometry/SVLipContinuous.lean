/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVLipBase
import RemovableSingularityLean.LocalGeometry.JOTranslateTrace
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Continuity of the Jacobi integrand

§2. No continuity of the orthonormal frames or shape
operators selected pointwise is assumed. The coordinate traces use
only first derivatives of the normal and reciprocal tangent vectors.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {s : Set Plane} {F : E3 → E3 → ℝ} {X N : Plane → E3}
  {A : Plane → E3 →L[ℝ] E3} {f : Plane → Fin 2 → E3}
local notation "Z" => (fun x => (X x,N x))
local notation "Y" => joDual X
local notation "ρ" => joArea X
local notation "q" => (fun x => joQ F (Z x) (f x) (fun i => A x (f x i)))
local notation "W" => (fun x => ∑ i, ‖A x (f x i)‖ ^ 2)

/-- Coordinate continuity of both the Jacobi coefficients and the squared
norm of the second fundamental form. -/
theorem sv_coefficients_continuous
    (hc : ∀ x ∈ s, ContDiffAt ℝ 2 X x)
    (hi : ∀ x ∈ s, Function.Injective (D X x))
    (hN : ∀ x ∈ s, ContDiffAt ℝ 1 N x)
    (hn : ∀ x ∈ s, ‖N x‖ = 1)
    (ht : ∀ x ∈ s, ∀ i, ⟪N x, D X x (b i)⟫ = 0)
    (hg : ∀ x ∈ s, ContDiffAt ℝ 3 (Function.uncurry F) (X x, N x))
    (ha : ∀ x ∈ s,
      (∀ i, A x (D X x (b i)) = D N x (b i)) ∧
      (∀ v w, ⟪A x v, w⟫ = ⟪v, A x w⟫) ∧ A x (N x) = 0 ∧
      Orthonormal ℝ (f x) ∧ (∀ i, ⟪N x, f x i⟫ = 0)) :
    ContinuousOn ρ s ∧ (∀ i, ContinuousOn (Y i) s) ∧
      ContinuousOn (fun x => joP F (Z x)) s ∧ ContinuousOn q s ∧ ContinuousOn W s := by
  have hY (i) : ContinuousOn (Y i) s :=
    fun x hx => ((jo_dual (hc x hx) (hi x hx) (ht x hx)).1 i).continuousAt.continuousWithinAt
  have hZ : ContinuousOn Z s := fun x hx =>
    ((hc x hx).continuousAt.prodMk (hN x hx).continuousAt).continuousWithinAt
  have hP : ContinuousOn (fun x => joP F (Z x)) s := fun x hx =>
    (RemovalCriteria.white_coefficients_smooth (hg x hx)).fst.continuousAt.comp_continuousWithinAt (f := Z)
      (hZ x hx)
  have hD (i) : ContinuousOn (fun x => D N x (b i)) s := fun x hx =>
    (((hN x hx).fderiv_right (m := 0) (by decide)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  let R := E3 →L[ℝ] E3 →L[ℝ] ℝ
  have htr (B : Plane → R) (hB : ContinuousOn B s) :
      ContinuousOn (fun x => ∑ i, B x (A x (f x i)) (A x (f x i))) s := by
    let V := fun x => ∑ i, ∑ j, ⟪Y j x, D N x (b i)⟫ * B x (Y i x) (D N x (b j))
    have hV : ContinuousOn V s :=
      continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        ((hY j).inner (hD i)).mul ((hB.clm_apply (hY i)).clm_apply (hD j))
    refine hV.congr fun x hx => ?_
    obtain ⟨hT, hA, hz, hf, he⟩ := ha x hx
    obtain ⟨-, hy, hd⟩ := jo_dual (hc x hx) (hi x hx) (ht x hx)
    simpa only [V, hT] using
      (jo_dual_square (hn x hx) (ht x hx) hy hd hf he hA hz (B x)).symm
  refine ⟨fun x hx => (jo_area_smooth (hc x hx) (hi x hx)).continuousAt.continuousWithinAt,
    hY, hP, ?_, ?_⟩
  · have hP' : ContinuousOn (fun x => D (joP F) (Z x)) s := fun x hx =>
      ((RemovalCriteria.white_coefficients_smooth (hg x hx)).fst.fderiv_right (m := 0)
        (by decide)).continuousAt.comp_continuousWithinAt (f := Z) (hZ x hx)
    have hH' : ContinuousOn (fun x => D (joH F) (Z x)) s := fun x hx =>
      ((RemovalCriteria.white_coefficients_smooth (hg x hx)).snd.fderiv_right (m := 0)
        (by decide)).continuousAt.comp_continuousWithinAt (f := Z) (hZ x hx)
    have hd : ContinuousOn (fun x => (N x,(0 : E3))) s :=
      hZ.snd.prodMk continuousOn_const
    have hr : ContinuousOn
        (fun x => ∑ i, D (joP F) (Z x) (N x,0) (f x i) (A x (f x i))) s := by
      have hR : ContinuousOn
          (fun x => ∑ i, D (joP F) (Z x) (N x,0) (Y i x) (D N x (b i))) s :=
        continuousOn_finsetSum _ fun i _ =>
          (((hP'.clm_apply hd).clm_apply (hY i)).clm_apply (hD i))
      refine hR.congr fun x hx => ?_
      obtain ⟨hT, -, -, hf, he⟩ := ha x hx
      obtain ⟨-, hy, hdual⟩ := jo_dual (hc x hx) (hi x hx) (ht x hx)
      simpa only [hT] using
        (jo_dual_shape (hn x hx) (ht x hx) hy hdual hf he
          (D (joP F) (Z x) (N x,0)) (A x)).symm
    exact (htr _ hP).add (hr.neg.sub (hH'.clm_apply hd))
  · refine (htr (fun _ => (toDual ℝ E3).toContinuousLinearMap) continuousOn_const).congr
      fun x _ => Finset.sum_congr rfl fun i _ => ?_
    exact (real_inner_self_eq_norm_sq _).symm

/-- Continuity of the chart density for a C¹ speed. -/
theorem svForm_continuous
    (hc : ∀ x ∈ s, ContDiffAt ℝ 2 X x)
    (hi : ∀ x ∈ s, Function.Injective (D X x))
    (hN : ∀ x ∈ s, ContDiffAt ℝ 1 N x)
    (hn : ∀ x ∈ s, ‖N x‖ = 1)
    (ht : ∀ x ∈ s, ∀ i, ⟪N x, D X x (b i)⟫ = 0)
    (hg : ∀ x ∈ s, ContDiffAt ℝ 3 (Function.uncurry F) (X x, N x))
    (ha : ∀ x ∈ s,
      (∀ i, A x (D X x (b i)) = D N x (b i)) ∧
      (∀ v w, ⟪A x v, w⟫ = ⟪v, A x w⟫) ∧ A x (N x) = 0 ∧
      Orthonormal ℝ (f x) ∧ (∀ i, ⟪N x, f x i⟫ = 0))
    {u : Plane → ℝ} (hu : ContDiff ℝ 1 u) :
    ContinuousOn (svForm F X N A f u) s := by
  obtain ⟨hr, hY, hP, hq, -⟩ := sv_coefficients_continuous hc hi hN hn ht hg ha
  have hG : ContinuousOn (svGrad X u) s :=
    continuousOn_finsetSum _ fun i _ =>
      ((hu.continuous_fderiv one_ne_zero).continuousOn.clm_apply continuousOn_const).smul (hY i)
  exact hr.mul (((hP.clm_apply hG).clm_apply hG).sub (hq.mul (hu.continuous.continuousOn.pow 2)))

end RemovableSingularityLean.LocalGeometry
