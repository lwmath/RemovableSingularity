/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialCritical
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# The connection of the polar frame

§7. Differentiate the projected position before
normalizing. Taking the component along v removes the derivative
of the normalization factor.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
open NormedSpace
local notation "D" => fderiv ℝ

/-- The polar frame from an ambient local normal, at regular points of the radius. -/
@[expose] noncomputable def radialChart (n : E3 → E3) (i : Fin 2) (y : E3) : E3 :=
  fluxOrientedFrame (n y) (normalize (svProj (n y) y)) i

theorem radial_chart_eq {n e : E3 → E3} {x : E3}
    (hx : x ≠ 0) (hn : ‖n x‖ = 1) (he : ‖e x‖ = 1) (ht : ⟪n x,e x⟫ = 0)
    (hγ : radialSpeed n x • (‖x‖ • tubeCross (n x) (e x)) = tubeCross (n x) x)
    (hp : 0 < radialSpeed n x) :
    ‖svProj (n x) x‖ = ‖x‖ * radialSpeed n x ∧
      (fun i => radialChart n i x) = fluxOrientedFrame (n x) (e x) := by
  have hr := norm_pos_iff.mpr hx
  have hu := radial_direction hn ht hγ
  have hs : ‖svProj (n x) x‖ = ‖x‖ * radialSpeed n x := by
    rw [hu,norm_smul,norm_smul,Real.norm_of_nonneg hp.le,
      Real.norm_of_nonneg hr.le,he,mul_one,mul_comm]
  have hv : normalize (svProj (n x) x) = e x := by
    rw [NormedSpace.normalize,hs,hu,smul_smul (radialSpeed n x) ‖x‖,mul_comm ‖x‖,
      inv_smul_smul₀ (mul_pos hp hr).ne']
  refine ⟨hs,?_⟩
  funext i
  rw [radialChart,hv]

theorem radial_chart_local {S : Set E3} {n N e : E3 → E3} {x : E3}
    (hx : x ≠ 0) (hc : ContinuousOn N S) (hxS : x ∈ S)
    (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y))
    (he : ∀ y ∈ S, ‖e y‖ = 1 ∧ ⟪N y,e y⟫ = 0)
    (hγ : ∀ y ∈ S, radialSpeed N y • (‖y‖ • tubeCross (N y) (e y)) = tubeCross (N y) y)
    (hp : 0 < radialSpeed N x) (hN : N =ᶠ[𝓝[S] x] n) :
    ∀ᶠ y in 𝓝[S] x, (fun i => radialChart n i y) = fluxOrientedFrame (N y) (e y) := by
  have hg : ContinuousWithinAt (radialSpeed N) S x :=
    (continuousWithinAt_const.sub
      (((continuousWithinAt_id.inner (𝕜 := ℝ) (hc x hxS)).div
        continuousAt_id.norm.continuousWithinAt (norm_ne_zero_iff.mpr hx)).pow 2)).sqrt
  filter_upwards [self_mem_nhdsWithin,hN,hg.eventually (lt_mem_nhds hp),
    mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds hx)] with y hy hyN hyp hy'
  have hu := (radial_chart_eq (n := N) (e := e) hy' (hn y hy).1
    (he y hy).1 (he y hy).2 (hγ y hy) hyp).2
  simp only [radialChart,← hyN]
  exact hu

theorem radial_connection {n : E3 → E3} {x : E3}
    (hn : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (hd : DifferentiableAt ℝ n x)
    (hp : svProj (n x) x ≠ 0) :
    let E := radialChart n
    (∀ i, DifferentiableAt ℝ (E i) x) ∧
    (∀ᶠ y in 𝓝 x, Orthonormal ℝ (fun i => E i y) ∧ ∀ i, ⟪n y,E i y⟫ = 0) ∧
    ∀ w, ‖svProj (n x) x‖ * ⟪D (E 0) x w,E 1 x⟫ =
      ⟪w,E 1 x⟫ - ⟪x,n x⟫ * ⟪D n x w,E 1 x⟫ := by
  intro E
  let Z := fun y => svProj (n y) y
  let a := fun y => ⟪n y,y⟫
  have hd' : DifferentiableAt ℝ (fun y : E3 => y) x := differentiableAt_id
  have ha : DifferentiableAt ℝ a x := hd.inner ℝ hd'
  have hz : DifferentiableAt ℝ Z x := hd'.sub (ha.smul hd)
  have he : DifferentiableAt ℝ (E 0) x :=
    ((hz.norm ℝ hp).inv (norm_ne_zero_iff.mpr hp)).smul hz
  have hE : ∀ᶠ y in 𝓝 x, Orthonormal ℝ (fun i => E i y) ∧ ∀ i, ⟪n y,E i y⟫ = 0 := by
    filter_upwards [hn,hz.continuousAt.eventually_ne hp] with y hy hy'
    refine flux_oriented_frame hy (norm_normalize hy') ?_
    rw [NormedSpace.normalize,real_inner_smul_right,tube_proj_tangent hy,mul_zero]
  refine ⟨?_,hE,?_⟩
  · intro i
    fin_cases i
    · exact he
    exact (tubeCrossL.differentiableAt.comp x hd).clm_apply he
  intro w
  have hnorm : (fun y => ‖Z y‖ • E 0 y) = Z :=
    funext fun _ => norm_smul_normalize _
  have hid : Z = fun y => y - a y • n y := rfl
  have hu := congrArg (fun u : E3 → E3 => ⟪D u x w,E 1 x⟫) hnorm
  rw [fderiv_fun_smul (hz.norm ℝ hp) he,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,hE.self_of_nhds.1.2 (by decide : (0:Fin 2) ≠ 1),mul_zero,add_zero] at hu
  have hw : ⟪D Z x w,E 1 x⟫ =
      ⟪w,E 1 x⟫ - ⟪x,n x⟫ * ⟪D n x w,E 1 x⟫ := by
    have hAn : DifferentiableAt ℝ (fun y => a y • n y) x := ha.smul hd
    rw [hid,fderiv_fun_sub hd' hAn,fderiv_fun_smul ha hd,fderiv_fun_id,sub_apply,
      add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,inner_sub_left,inner_add_left,
      real_inner_smul_left,real_inner_smul_left,hE.self_of_nhds.2 1,mul_zero,add_zero]
    change ⟪w,E 1 x⟫ - ⟪n x,x⟫ * _ = _
    rw [real_inner_comm (n x) x]
  exact hu.trans hw

end RemovableSingularityLean.StableRemoval
