/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffFields
import RemovableSingularityLean.OneSidedCurvature.TubeHeightJet
import RemovableSingularityLean.LocalGeometry.JOShapeSpeed
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Continuity of the corrected affine fields

§4. The ambient coefficient formula is continuous both
on the comparison surface and along the reference graph. Compose the
latter with vertical projection before subtracting the lifted terms.
No tangent frame enters these formulas.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Shape" => E3 →L[ℝ] E3
local notation "Data" => ((E3 × ℝ) × (E3 × Shape)) × (E3 × E3)
local notation "B" => ball (0 : E3) 1

variable {F : E3 → E3 → ℝ} {M U : Set E3} {e t : E3} {w : E3 → ℝ} {L : ℝ}
  {N : E3 → E3} {A : E3 → Shape}

private theorem tube_aff_value_continuous
    (hf : ∀ x ∈ B, ∀ n, n ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (he : ‖e‖ = 1) (ht : ‖t‖ = 1)
    (hw : ∀ x ∈ U, ContDiffAt ℝ 2 w (x - ⟪e,x⟫ • e))
    (hl : ∀ x ∈ U, ‖D w (x - ⟪e,x⟫ • e)‖ ≤ 1)
    (hm : ∀ x ∈ U, ‖D (D w) (x - ⟪e,x⟫ • e)‖ ≤ L)
    (hU : U ⊆ B) (hM : M ⊆ U)
    (hN : ContinuousOn N M) (hn : ∀ x ∈ M, ‖N x‖ = 1) (hA : ContinuousOn A M) :
    ContinuousOn (fun x => tubeAffValue F e t w x (N x) (A x)) M := by
  let c := fun j y => ⟪b₃ j,svProj (leafNormal (graphHeight e w) y) t⟫
  refine continuousOn_finsetSum _ fun j _ => ?_
  have hc (x) (hx : x ∈ M) : ContDiffAt ℝ 1 (c j) x :=
    (tube_aff_coeff he hw hl hm (hM hx) ((b₃).orthonormal.1 j) ht).1
  have hc' : ContinuousOn (c j) M :=
    fun x hx => (hc x hx).continuousAt.continuousWithinAt
  have hdc : ContinuousOn (D (c j)) M :=
    fun x hx => ((hc x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hgrad : ContinuousOn (gradient (c j)) M :=
    (toDual ℝ E3).symm.continuous.comp_continuousOn hdc
  let q : E3 → Data := fun x => (((b₃ j,c j x),(gradient (c j) x,A x)),(x,N x))
  have hq : ContinuousOn q M :=
    ((continuousOn_const.prodMk hc').prodMk (hgrad.prodMk hA)).prodMk
      (continuousOn_id.prodMk hN)
  intro x hx
  have hg := hf x (hU (hM hx)) (N x) (norm_ne_zero_iff.mp ((hn x hx).trans_ne one_ne_zero))
  exact (tube_aff_model_smooth (q := q x) hg).continuousAt.comp_continuousWithinAt
    (f := q) (hq x hx)

/-- The corrected pair is continuous on any part of the window where
the chosen unit normal and shape are continuous. -/
theorem tube_aff_fields_continuous
    (hf : ∀ x ∈ B, ∀ n, n ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (he : ‖e‖ = 1) (ht : ‖t‖ = 1)
    (hw : ∀ x ∈ U, ContDiffAt ℝ 2 w (x - ⟪e,x⟫ • e))
    (hl : ∀ x ∈ U, ‖D w (x - ⟪e,x⟫ • e)‖ ≤ 1)
    (hm : ∀ x ∈ U, ‖D (D w) (x - ⟪e,x⟫ • e)‖ ≤ L)
    (hU : U ⊆ B) (hM : M ⊆ U)
    (hfoot : ∀ x ∈ M, x + (-graphHeight e w x) • e ∈ U)
    (hN : ContinuousOn N M) (hn : ∀ x ∈ M, ‖N x‖ = 1) (hA : ContinuousOn A M) :
    ContinuousOn (fun x => tubeAffFields F e t w x (N x) (A x)) M := by
  let h := graphHeight e w
  let m := leafNormal h
  let p := fun x => x + (-h x) • e
  have hc (x) (hx : x ∈ U) : ContDiffAt ℝ 2 h x := (tube_height_jet he hw hl hm hx).1
  have hgrad : ContinuousOn (gradient h) U :=
    fun x hx => (jo_grad_contdiff (hc x hx)).continuousAt.continuousWithinAt
  have hne (x) (hx : x ∈ U) : 0 < ‖gradient h x‖ :=
    zero_lt_one.trans_le (tube_height_jet he hw hl hm hx).2.1.1
  have hmc : ContinuousOn m U :=
    (hgrad.norm.inv₀ (fun x hx => (hne x hx).ne')).smul hgrad
  have hmu (x) (hx : x ∈ U) : ‖m x‖ = 1 :=
    NormedSpace.norm_normalize (norm_pos_iff.mp (hne x hx))
  have hP := tube_aff_value_continuous hf he ht hw hl hm hU hM hN hn hA
  have hQ₀ := tube_aff_value_continuous hf he ht hw hl hm hU (Subset.refl U) hmc hmu
    (weight_reference he hw hl)
  have hh : ContinuousOn h M :=
    fun x hx => (hc x (hM hx)).continuousAt.continuousWithinAt
  have hp : ContinuousOn p M := continuousOn_id.add (hh.neg.smul continuousOn_const)
  have hmaps : MapsTo p M U := fun _ hx => hfoot _ hx
  have hQ := hQ₀.comp hp hmaps
  have hm' := hmc.comp hp hmaps
  have hlam := hgrad.norm.comp hp hmaps
  have hV := (toDual ℝ E3).symm.continuous.comp_continuousOn hQ.fst
  have hY := hlam.smul (hV.sub ((hm'.inner (𝕜 := ℝ) hV).smul hm'))
  have hdot : ContinuousOn (fun x => ⟪N x,e⟫) M := hN.inner continuousOn_const
  have hflux := (hdot.smul hY).sub ((hN.inner (𝕜 := ℝ) hY).smul (continuousOn_const (c := e)))
  exact (hP.fst.sub ((toDual ℝ E3).continuous.comp_continuousOn hflux)).prodMk
    (hP.snd.sub (hdot.mul (hlam.mul hQ.snd)))

end RemovableSingularityLean.OneSidedCurvature
