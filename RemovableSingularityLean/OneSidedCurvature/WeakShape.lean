/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOWeakProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-!
# Weak derivatives of shape entries in a moving frame

§4. Write a moving graph direction in the fixed basis of the
parameter plane. Pairing the normal derivative with a second moving
field costs one derivative of each field and one weak second derivative
of the normal. The identity only uses the fixed projection to the plane.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric MeasureTheory Set LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "b" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "B" => ball (0 : Plane)
local notation "K" => closedBall (0 : Plane)
local notation "μ" => fun t : ℝ => volume.restrict (B t)

variable {p : ℝ≥0∞} {r R : ℝ}

theorem weak_shape_sum {ι : Type} [Fintype ι] (hp : 1 ≤ p) (v : Plane)
    {u g a : ι → Plane → ℝ} {A T : Plane → ℝ}
    (hu : ∀ i, ContinuousOn (u i) (K r)) (hg : ∀ i, MemLp (g i) p (μ r))
    (ha : ∀ i, ∀ x ∈ K r, ContDiffAt ℝ 1 (a i) x)
    (hw : ∀ i, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B r →
      (∫ x in B r, g i x * ψ x) = -(∫ x in B r, u i x * D ψ x v))
    (hA : ∀ x, A x = ∑ i, u i x * a i x)
    (hT : ∀ x ∈ B r, T x = ∑ i, (g i x * a i x + u i x * D (a i) x v)) :
    MemLp T p (μ r) ∧
    ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B r →
      (∫ x in B r, T x * φ x) = -(∫ x in B r, A x * D φ x v) := by
  let Z := fun i x => g i x * a i x + u i x * D (a i) x v
  have hh (i) := jo_weak_product hp v (hu i) (hg i) (ha i) (hw i)
  have hz (i) : MemLp (Z i) p (μ r) := (hh i).1
  constructor
  · have he : T =ᵐ[μ r] fun x => ∑ i, Z i x :=
      (ae_restrict_mem measurableSet_ball).mono hT
    exact (memLp_congr_ae he).mpr (memLp_finsetSum _ (fun i _ => hz i))
  intro φ hφ hs ht
  have hd : Continuous (fun x => D φ x v) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi (i) := jo_disk_integrable hp (hz i) hφ.continuous.continuousOn
  have hi' (i) : IntegrableOn (fun x => D φ x v • (u i x * a i x)) (B r) :=
    jo_disk_integrable hp (jo_disk_memLp ((hu i).mul
      (show ContinuousOn (a i) (K r) from
        fun x hx => (ha i x hx).continuousAt.continuousWithinAt)) p) hd.continuousOn
  calc
    _ = ∫ x in B r, ∑ i, φ x • Z i x := by
      refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
      rw [hT x hx, mul_comm, Finset.mul_sum]
      rfl
    _ = -(∫ x in B r, ∑ i, D φ x v • (u i x * a i x)) := by
      rw [integral_finsetSum _ (fun i _ => hi i), integral_finsetSum _ (fun i _ => hi' i),
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => (hh i).2 φ hφ hs ht
    _ = _ := by
      congr 1
      refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
      rw [hA, mul_comm, Finset.mul_sum]
      rfl

private theorem weak_shape_inner (hp : 1 ≤ p) (v : Plane) {u g F : Plane → Space}
    (hu : ContinuousOn u (K r)) (hg : MemLp g p (μ r))
    (hF : ∀ x ∈ K r, ContDiffAt ℝ 1 F x)
    (hw : ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B r →
      (∫ x in B r, ψ x • g x) = -(∫ x in B r, D ψ x v • u x)) :
    let T := fun x => ⟪g x, F x⟫ + ⟪u x, D F x v⟫
    MemLp T p (μ r) ∧
    ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B r →
      (∫ x in B r, T x * φ x) = -(∫ x in B r, ⟪u x, F x⟫ * D φ x v) := by
  intro T
  have hsum (y z : Space) : ⟪y, z⟫ = ∑ j, ⟪b j, y⟫ * ⟪b j, z⟫ := by
    conv_lhs => rw [← (b).sum_inner_mul_inner y z]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm y]
  refine weak_shape_sum (u := fun j x => ⟪b j, u x⟫) (g := fun j x => ⟪b j, g x⟫)
    (a := fun j x => ⟪b j, F x⟫) (A := fun x => ⟪u x, F x⟫) hp v
    (fun j => continuousOn_const.inner hu) (fun j => hg.const_inner (b j))
    (fun j x hx => contDiffAt_const.inner ℝ (hF x hx)) ?_ (fun _ => hsum _ _) ?_
  · intro j ψ hψ hs ht
    have hi := jo_disk_integrable hp hg hψ.continuous.continuousOn
    have hd : Continuous (fun x => D ψ x v) :=
      (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hi' := jo_disk_integrable hp (jo_disk_memLp hu p) hd.continuousOn
    have he := congrArg (fun z => ⟪b j, z⟫) (hw ψ hψ hs ht)
    rw [inner_neg_right, ← integral_inner hi, ← integral_inner hi'] at he
    simpa only [real_inner_smul_right, mul_comm] using he
  · intro x hx
    have hd := (hF x (ball_subset_closedBall hx)).differentiableAt one_ne_zero
    unfold T
    rw [hsum (g x), hsum (u x), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_inner_apply ℝ (differentiableAt_const (b j)) hd,
      fderiv_const_apply, zero_apply, inner_zero_left, add_zero]

/-- Weak derivative of a shape entry in two moving fields. The three
terms differentiate the normal derivative, its input and the field
paired with its output. No frame or orientation conditions are needed. -/
theorem weak_shape_entry {ν : Plane → Space} {h : Fin 2 → Fin 2 → Plane → Space}
    (hr : r < R) (hp : 1 ≤ p)
    (hν : ∀ x ∈ B R, ContDiffAt ℝ 1 ν x) (hLp : ∀ i j, MemLp (h i j) p (μ r))
    (hweak : ∀ i j, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B r →
      (∫ x in B r, ψ x • h i j x) = -(∫ x in B r, D ψ x (e j) • D ν x (e i)))
    (Q : Space →L[ℝ] Plane) {E F : Plane → Space}
    (hE : ∀ x ∈ B R, ContDiffAt ℝ 1 E x) (hF : ∀ x ∈ B R, ContDiffAt ℝ 1 F x) (k : Fin 2) :
    let A := fun x => ⟪D ν x (Q (E x)), F x⟫
    let T := fun x => ⟪∑ i, (e).repr (Q (E x)) i • h i k x, F x⟫ +
      ⟪D ν x (Q (D E x (e k))), F x⟫ + ⟪D ν x (Q (E x)), D F x (e k)⟫
    MemLp T p (μ r) ∧
    ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B r →
      (∫ x in B r, T x * φ x) = -(∫ x in B r, A x * D φ x (e k)) := by
  intro A T
  have hsub : K r ⊆ B R := closedBall_subset_ball hr
  let P := fun i => (innerSL ℝ (e i)).comp Q
  let u := fun i x => D ν x (e i)
  let g := fun i x => ⟪h i k x, F x⟫ + ⟪u i x, D F x (e k)⟫
  have hu (i) : ContinuousOn (u i) (K r) := by
    intro x hx
    have hc := (hν x (hsub hx)).fderiv_right (m := 0) (by decide)
    exact (hc.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have hFc : ContinuousOn F (K r) := fun x hx => (hF x (hsub hx)).continuousAt.continuousWithinAt
  have hh (i) := weak_shape_inner hp (e k) (hu i) (hLp i k)
    (fun x hx => hF x (hsub hx)) (hweak i k)
  have he (x : Plane) (w : Plane) (z : Space) :
      ⟪D ν x w, z⟫ = ∑ i, ⟪u i x, z⟫ * ⟪e i, w⟫ := by
    conv_lhs => rw [← (e).sum_repr' w, map_sum, sum_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, real_inner_smul_left, mul_comm]
  refine weak_shape_sum (u := fun i x => ⟪u i x, F x⟫) (g := g) (a := fun i => P i ∘ E)
    (A := A) (T := T) hp (e k) (fun i => (hu i).inner hFc) (fun i => (hh i).1)
    (fun i x hx => (P i).contDiff.contDiffAt.comp x (hE x (hsub hx)))
    (fun i => (hh i).2) (fun x => he x _ _) ?_
  intro x hx
  have hd := (hE x (ball_subset_ball hr.le hx)).differentiableAt one_ne_zero
  unfold T
  rw [sum_inner, he x (Q (D E x (e k))), he x (Q (E x)), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(P i).fderiv_comp_left hd]
  simp only [g, P, real_inner_smul_left, OrthonormalBasis.repr_apply_apply, Function.comp_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  ring

end RemovableSingularityLean.OneSidedCurvature
