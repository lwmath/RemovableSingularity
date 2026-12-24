/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffModel
import RemovableSingularityLean.LocalGeometry.ChartHessian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The affine source as a function of the first two joint derivatives

§4. Bound the same polynomial and its first derivative on
a closed ball before choosing the integrand. This avoids taking a
different compactness constant for each rescaling.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Shape" => E3 →L[ℝ] E3
local notation "Args" => (E3 × ℝ) × (E3 × Shape)
local notation "W" => E3 × E3
local notation "Jet" => E3 × (W →L[ℝ] ℝ) × (W →L[ℝ] W →L[ℝ] ℝ)
local notation "Data" => Args × Jet

@[expose] noncomputable def tubeAffPolynomial (q : Data) : (E3 →L[ℝ] ℝ) × ℝ :=
  let a := q.1.1.1
  let c := q.1.1.2
  let v := q.1.2.1
  let A := q.1.2.2
  let n := q.2.1
  let g := q.2.2.1
  let J := q.2.2.2
  let r := svProj n v
  let H := (J (0,r)).comp (ContinuousLinearMap.inr ℝ E3 E3)
  let C := (J (a,0)).comp (ContinuousLinearMap.inr ℝ E3 E3)
  let L := g (a,0) * (∑ i, ⟪b₃ i,A (b₃ i)⟫) + J (a,0) (n,0)
  (⟪a,n⟫ • H - c • C.comp (svProj n), H (A a) + C r - c * L)

theorem tube_aff_polynomial_eq {F : E3 → E3 → ℝ} {x n : E3}
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n)) (a : E3) (c : ℝ) (v : E3) (A : Shape) :
    let G := Function.uncurry F
    tubeAffModel F a c v A (x,n) =
      tubeAffPolynomial (((a,c),v,A),n,D G (x,n),D (D G) (x,n)) := by
  intro G
  have hP (r : E3) : joP F (x,n) r =
      (D (D G) (x,n) (0,r)).comp (ContinuousLinearMap.inr ℝ E3 E3) := by
    apply ContinuousLinearMap.ext
    intro w
    exact chart_vertical_hessian (hg.of_le (by decide)) r w
  unfold tubeAffModel tubeAffZ
  simp only [hP]
  rfl

private theorem tube_aff_polynomial_smooth (q : Data) : ContDiffAt ℝ 1 tubeAffPolynomial q := by
  have ha : ContDiffAt ℝ 1 (fun t : Data => t.1.1.1) q := contDiffAt_fst.fst.fst
  have hc : ContDiffAt ℝ 1 (fun t : Data => t.1.1.2) q := contDiffAt_fst.fst.snd
  have hA : ContDiffAt ℝ 1 (fun t : Data => t.1.2.2) q := contDiffAt_fst.snd.snd
  have hn : ContDiffAt ℝ 1 (fun t : Data => t.2.1) q := contDiffAt_snd.fst
  have hp : ContDiffAt ℝ 1 (fun t : Data => svProj t.2.1) q :=
    contDiffAt_const.sub (((innerSL ℝ (E := E3)).contDiff.contDiffAt.comp q hn).smulRight hn)
  have hr := hp.clm_apply (show ContDiffAt ℝ 1 (fun t : Data => t.1.2.1) q from
    contDiffAt_fst.snd.fst)
  have hD₂ : ContDiffAt ℝ 1 (fun t : Data => t.2.2.2) q := contDiffAt_snd.snd.snd
  have hd : ContDiffAt ℝ 1 (fun t : Data => t.2.2.1) q := contDiffAt_snd.snd.fst
  have hH : ContDiffAt ℝ 1 (fun t : Data =>
      (t.2.2.2 (0,svProj t.2.1 t.1.2.1)).comp (ContinuousLinearMap.inr ℝ E3 E3)) q :=
    (hD₂.clm_apply (contDiffAt_const.prodMk hr)).clm_comp contDiffAt_const
  have ha' := ha.prodMk (contDiffAt_const (c := (0 : E3)))
  have hC : ContDiffAt ℝ 1 (fun t : Data =>
      (t.2.2.2 (t.1.1.1,0)).comp (ContinuousLinearMap.inr ℝ E3 E3)) q :=
    (hD₂.clm_apply ha').clm_comp contDiffAt_const
  have htr : ContDiffAt ℝ 1 (fun t : Data => ∑ i, ⟪b₃ i,t.1.2.2 (b₃ i)⟫) q :=
    ContDiffAt.sum fun i _ => contDiffAt_const.inner ℝ (hA.clm_apply contDiffAt_const)
  have hL := ((hd.clm_apply ha').mul htr).add
    ((hD₂.clm_apply ha').clm_apply (hn.prodMk (contDiffAt_const (c := (0 : E3)))))
  exact (((ha.inner ℝ hn).smul hH).sub (hc.smul (hC.clm_comp hp))).prodMk
    (((hH.clm_apply (hA.clm_apply ha)).add (hC.clm_apply hr)).sub (hc.mul hL))

private theorem tube_aff_map_bound {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [ProperSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (J : X → Y)
    (hc : ∀ q, ContDiffAt ℝ 1 J q) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ closedBall (0 : X) R, ‖J x‖ ≤ C ∧
      ∀ y ∈ closedBall (0 : X) R, ‖J x - J y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0 : X) R).exists_bound_of_continuousOn
    (f := fun q => (J q,D J q)) fun q _ =>
      ((hc q).continuousAt.prodMk
        ((hc q).continuousAt_fderiv one_ne_zero)).continuousWithinAt
  have hb (z) (hz : z ∈ closedBall (0 : X) R) : ‖J z‖ ≤ max 1 L ∧ ‖D J z‖ ≤ max 1 L := by
    have H := (hL z hz).trans (le_max_right 1 L)
    rwa [Prod.norm_def,max_le_iff] at H
  refine ⟨max 1 L,zero_lt_one.trans_le (le_max_left _ _),fun x hx => ⟨(hb x hx).1,?_⟩⟩
  intro y hy
  exact (convex_closedBall (0 : X) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hc z).differentiableAt one_ne_zero)
    (fun z hz => (hb z hz).2) hy hx

theorem tube_aff_polynomial_bound (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ closedBall (0 : Data) R, ‖tubeAffPolynomial x‖ ≤ C ∧
      ∀ y ∈ closedBall (0 : Data) R, ‖tubeAffPolynomial x - tubeAffPolynomial y‖ ≤ C * ‖x - y‖ := by
  let : FiniteDimensional ℝ W := inferInstance
  let : FiniteDimensional ℝ (W →L[ℝ] ℝ) := ContinuousLinearMap.finiteDimensional
  let : FiniteDimensional ℝ (W →L[ℝ] W →L[ℝ] ℝ) := ContinuousLinearMap.finiteDimensional
  let : ProperSpace (W →L[ℝ] ℝ) := FiniteDimensional.proper ℝ (W →L[ℝ] ℝ)
  let : ProperSpace (W →L[ℝ] W →L[ℝ] ℝ) := FiniteDimensional.proper ℝ (W →L[ℝ] W →L[ℝ] ℝ)
  let : ProperSpace Jet := inferInstance
  let : ProperSpace Args := inferInstance
  exact tube_aff_map_bound tubeAffPolynomial tube_aff_polynomial_smooth R

end RemovableSingularityLean.OneSidedCurvature
