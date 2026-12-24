/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Continuous orthonormal frames in a surface chart

§2 of `gaplemma`. Apply Gram–Schmidt to the columns of the
differential, keeping track of their preimages in chart coordinates.
This also gives continuity of the inverse change of coordinates.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open InnerProductSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {s : Set Plane} {D : Plane → Plane →L[ℝ] Space}

/-- Lift Gram–Schmidt through the differential, subtracting each projection
with the same scalar coefficient in the parameter plane. -/
private theorem exists_gramSchmidt_lift (b : Fin 2 → Plane)
    (hD : ContinuousOn D s) (hlin : ∀ x ∈ s, LinearIndependent ℝ (D x ∘ b))
    (j : Fin 2) :
    ∃ w : Plane → Plane, ContinuousOn w s ∧
      ∀ x ∈ s, D x (w x) = gramSchmidt ℝ (D x ∘ b) j := by
  induction j using (wellFounded_lt (α := Fin 2)).induction with
  | h j ih =>
    choose! u hu he using ih
    let a (i : Fin 2) (x : Plane) := ⟪D x (u i x), D x (b j)⟫ / ‖D x (u i x)‖ ^ 2
    refine ⟨fun x => b j - ∑ i ∈ Finset.Iio j, a i x • u i x, ?_, ?_⟩
    · refine continuousOn_const.sub (continuousOn_finsetSum _ fun i hi => ?_)
      have hij := Finset.mem_Iio.mp hi
      have hc := hD.clm_apply (hu i hij)
      refine ContinuousOn.smul ((hc.inner (𝕜 := ℝ) (hD.clm_apply continuousOn_const)).div
        (hc.norm.fun_pow 2) ?_) (hu i hij)
      intro x hx
      rw [he i hij x hx]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i (hlin x hx)))
    · intro x hx
      rw [map_sub, map_sum, sub_eq_iff_eq_add]
      refine (gramSchmidt_def'' ℝ (D x ∘ b) j).trans (congrArg (_ + ·) ?_)
      apply Finset.sum_congr rfl
      intro i hi
      simp only [map_smul, a, he i (Finset.mem_Iio.mp hi) x hx, Function.comp_apply,
        RCLike.ofReal_real_eq_id, id_eq]

/-- Normalize the lifted vectors and extend them linearly in the chart basis. -/
private theorem exists_orthonormal_lift (hD : ContinuousOn D s)
    (hreg : ∀ x ∈ s, Function.Injective (D x)) :
    ∃ B : Plane → Plane →ₗ[ℝ] Plane, (∀ v, ContinuousOn (fun x => B x v) s) ∧
      ∀ x ∈ s, Orthonormal ℝ (((D x).toLinearMap.comp (B x)) ∘
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hlin (x) (hx : x ∈ s) : LinearIndependent ℝ (D x ∘ b) :=
    b.linearIndependent.map' (D x).toLinearMap (LinearMap.ker_eq_bot.mpr (hreg x hx))
  choose u hu he using exists_gramSchmidt_lift b hD hlin
  let z (x : Plane) (j : Fin 2) := ‖D x (u j x)‖⁻¹ • u j x
  refine ⟨fun x => b.constr ℝ (z x), ?_, ?_⟩
  · intro v
    simp only [Module.Basis.constr_apply_fintype]
    refine continuousOn_finsetSum _ fun j _ => ContinuousOn.fun_const_smul ?_ _
    refine ((hD.clm_apply (hu j)).norm.inv₀ ?_).smul (hu j)
    intro x hx
    rw [he j x hx]
    exact norm_ne_zero_iff.mpr (gramSchmidt_ne_zero j (hlin x hx))
  · intro x hx
    have hz : ((D x).toLinearMap.comp (b.constr ℝ (z x))) ∘ b =
        gramSchmidtNormed ℝ (D x ∘ b) := by
      funext j
      simp only [Function.comp_apply, LinearMap.comp_apply, Module.Basis.constr_basis, z,
        ContinuousLinearMap.coe_coe, map_smul, he j x hx, gramSchmidtNormed,
        RCLike.ofReal_real_eq_id, id_eq]
    exact hz.symm ▸ gramSchmidtNormed_orthonormal (hlin x hx)

/-- The differential of a regular surface chart factors through a continuous
orthonormal frame. The tangent vectors in the frame also have continuous
representatives in the parameter plane. -/
theorem exists_gap_orthoframe {X : Plane → Space}
    (hs : IsOpen s) (hX : ContDiffOn ℝ 2 X s)
    (hreg : ∀ x ∈ s, Function.Injective (fderiv ℝ X x)) :
    ∃ (i : Plane → Plane →ₗᵢ[ℝ] Space) (e : Plane → Plane ≃L[ℝ] Plane),
      (∀ x ∈ s, HasFDerivAt X ((i x).toContinuousLinearMap.comp (e x).toContinuousLinearMap) x) ∧
      (∀ v, ContinuousOn (fun x => i x v) s) ∧
      (∀ v, ContinuousOn (fun x => (e x).symm v) s) := by
  have hD := hX.continuousOn_fderiv_of_isOpen hs (by decide)
  obtain ⟨B, hc, ho⟩ := exists_orthonormal_lift hD hreg
  have hf (x) (hx : x ∈ s) :
      ∃ (i : Plane →ₗᵢ[ℝ] Space) (e : Plane ≃L[ℝ] Plane),
        (∀ v, i v = fderiv ℝ X x (B x v)) ∧ ∀ v, e.symm v = B x v := by
    let i := ((fderiv ℝ X x).toLinearMap.comp (B x)).isometryOfOrthonormal
      (v := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal (ho x hx)
    have hinj : Function.Injective (B x) :=
      fun _ _ h => i.injective (congrArg (fderiv ℝ X x) h)
    let e := LinearEquiv.ofBijective (B x) ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    exact ⟨i, e.toContinuousLinearEquiv.symm, fun _ => rfl, fun _ => rfl⟩
  have : Nonempty (Plane →ₗᵢ[ℝ] Space) :=
    ⟨LinearIsometry.piLpExtendByZero 2 ℝ ℝ Fin.castSuccEmb⟩
  choose! i e hi he using hf
  refine ⟨i, e, ?_, ?_, ?_⟩
  · intro x hx
    have hd := ((hX.differentiableOn (by decide)).differentiableAt (hs.mem_nhds hx)).hasFDerivAt
    have heq : (i x).toContinuousLinearMap.comp (e x).toContinuousLinearMap = fderiv ℝ X x := by
      apply ContinuousLinearMap.ext
      intro v
      change i x (e x v) = _
      rw [hi x hx, ← he x hx, ContinuousLinearEquiv.symm_apply_apply]
    rw [heq]
    exact hd
  · exact fun v => (hD.clm_apply (hc v)).congr (fun x hx => hi x hx v)
  · exact fun v => (hc v).congr (fun x hx => he x hx v)

end RemovableSingularityLean.LocalGeometry
