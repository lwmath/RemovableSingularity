/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffProduct
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases

/-!
# Comparing the affine coefficients in a fixed frame

§4. For the zero extension of the shape, the ambient trace
equals the tangent trace. Holding the ambient coefficient and its
gradient fixed now gives a C¹ function of all the remaining data.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Shape" => E3 →L[ℝ] E3
local notation "Args" => (E3 × ℝ) × (E3 × Shape)
local notation "Data" => Args × (E3 × E3)
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "B" => ball (0 : E3) 1
variable {F : E3 → E3 → ℝ}

/-- One summand of the flux and source with the coefficient gradient
projected to the current tangent space. -/
@[expose] noncomputable def tubeAffModel (F : E3 → E3 → ℝ) (a : E3) (c : ℝ)
    (v : E3) (A : Shape) (z : E3 × E3) : (E3 →L[ℝ] ℝ) × ℝ :=
  let r := svProj z.2 v
  let L := D (Function.uncurry F) z (a,0) * (∑ i, ⟪b₃ i,A (b₃ i)⟫) +
    D (D (Function.uncurry F)) z (a,0) (z.2,0)
  (tubeAffZ F z a c r, joP F z r (A a) + tubeAffC F a z r - c * L)

theorem tube_aff_model_eq {n : E3} {f : Fin 2 → E3} {A : Shape}
    (hn : ‖n‖ = 1) (hf : Orthonormal ℝ f) (ht : ∀ i, ⟪n,f i⟫ = 0)
    (hA : A n = 0) (F : E3 → E3 → ℝ) (x a : E3) (c : ℝ) (v : E3) :
    tubeAffModel F a c v A (x,n) =
      (tubeAffZ F (x,n) a c (svProj n v),tubeAffG F (x,n) A f a c (svProj n v)) := by
  have hen (k) : ⟪f k,n⟫ = 0 := (real_inner_comm n _).trans (ht k)
  let u : Fin 3 → E3 := ![f 0, f 1, n]
  have hu : Orthonormal ℝ u := by
    refine orthonormal_iff_ite.mpr fun k l => ?_
    fin_cases k <;> fin_cases l <;>
      simp [u, orthonormal_iff_ite.mp hf, ht, hen, hn, hf.1]
  let b := OrthonormalBasis.mk hu
    (hu.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  have h := (A.toLinearMap.trace_eq_sum_inner b₃).symm.trans (A.toLinearMap.trace_eq_sum_inner b)
  have he : (∑ i, ⟪b₃ i,A (b₃ i)⟫) = ∑ i, ⟪f i,A (f i)⟫ := by
    simpa [b,u,OrthonormalBasis.coe_mk,Fin.sum_univ_three,Fin.sum_univ_two,hA] using h
  unfold tubeAffModel
  rw [he]
  rfl

theorem tube_aff_model_smooth {q : Data}
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) q.2) :
    ContDiffAt ℝ 1 (fun t : Data =>
      tubeAffModel F t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2 t.2) q := by
  have ha : ContDiffAt ℝ 1 (fun t : Data => t.1.1.1) q := contDiffAt_fst.fst.fst
  have hc : ContDiffAt ℝ 1 (fun t : Data => t.1.1.2) q := contDiffAt_fst.fst.snd
  have hA : ContDiffAt ℝ 1 (fun t : Data => t.1.2.2) q := contDiffAt_fst.snd.snd
  have hn : ContDiffAt ℝ 1 (fun t : Data => t.2.2) q := contDiffAt_snd.snd
  have hp : ContDiffAt ℝ 1 (fun t : Data => svProj t.2.2) q :=
    contDiffAt_const.sub (((innerSL ℝ (E := E3)).contDiff.contDiffAt.comp q hn).smulRight hn)
  have hr := hp.clm_apply (show ContDiffAt ℝ 1 (fun t : Data => t.1.2.1) q from
    contDiffAt_fst.snd.fst)
  have hP : ContDiffAt ℝ 1 (fun t : Data => joP F t.2) q :=
    (white_coefficients_smooth hg).fst.comp q contDiffAt_snd
  have hD := hg.fderiv_right (m := 2) (by decide)
  have hD₂ : ContDiffAt ℝ 1 (fun t : Data => D (D (Function.uncurry F)) t.2) q :=
    (hD.fderiv_right (m := 1) (by decide)).comp q contDiffAt_snd
  have hd : ContDiffAt ℝ 1 (fun t : Data => D (Function.uncurry F) t.2) q :=
    (hD.of_le (by decide)).comp q contDiffAt_snd
  have ha' := ha.prodMk (contDiffAt_const (c := (0 : E3)))
  have hC : ContDiffAt ℝ 1 (fun t : Data => tubeAffC F t.1.1.1 t.2) q :=
    (hD₂.clm_apply ha').clm_comp contDiffAt_const
  have htr : ContDiffAt ℝ 1 (fun t : Data => ∑ i, ⟪b₃ i,t.1.2.2 (b₃ i)⟫) q :=
    ContDiffAt.sum fun i _ => contDiffAt_const.inner ℝ (hA.clm_apply contDiffAt_const)
  have hL := ((hd.clm_apply ha').mul htr).add
    ((hD₂.clm_apply ha').clm_apply (hn.prodMk (contDiffAt_const (c := (0 : E3)))))
  exact (((ha.inner ℝ hn).smul (hP.clm_apply hr)).sub (hc.smul (hC.clm_comp hp))).prodMk
    ((((hP.clm_apply hr).clm_apply (hA.clm_apply ha)).add (hC.clm_apply hr)).sub (hc.mul hL))

end RemovableSingularityLean.OneSidedCurvature
