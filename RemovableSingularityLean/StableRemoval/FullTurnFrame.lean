/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnGamma
public import RemovableSingularityLean.OneSidedCurvature.TubeOrientation
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An oriented measurable frame on all radial levels

§7. Away from the critical set normalize n × x. On
the critical set use n × a for a fixed unit vector a. If n is
parallel to a, a second coordinate vector works directly.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria Weights
open NormedSpace
open scoped RealInnerProductSpace

local notation "μ" => radialMeasure

private theorem full_turn_cross_normal (n x : E3) : ⟪n,tubeCross n x⟫ = 0 := by
  rw [real_inner_comm]
  simp [EuclideanSpace.inner_eq_star_dotProduct,tubeCross]

private theorem full_turn_cross_norm {x n : E3} (hx : x ≠ 0) (hn : ‖n‖ = 1) :
    Real.sqrt (1 - (⟪x,n⟫/‖x‖)^2) * ‖x‖ = ‖tubeCross n x‖ := by
  have hr := norm_pos_iff.mpr hx
  have hnn : 0 ≤ 1 - (⟪x,n⟫/‖x‖)^2 := by
    apply sub_nonneg.mpr
    rw [← sq_abs,abs_div,abs_of_pos hr]
    exact pow_le_one₀ (by positivity) ((div_le_iff₀ hr).mpr
      (by simpa only [hn,mul_one,one_mul] using abs_real_inner_le_norm x n))
  apply (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow,Real.sq_sqrt hnn,tubeCross_norm_sq,hn,one_pow,one_mul,real_inner_comm n x]
  field_simp

private theorem full_turn_axis {a b n : E3} (ha : ‖a‖ = 1) (hab : ⟪a,b⟫ = 0)
    (hz : tubeCross n a = 0) : ⟪n,b⟫ = 0 := by
  have ht := tubeCross_cross a n a
  rw [hz,← tubeCrossL_apply,map_zero,real_inner_self_eq_norm_sq,ha,one_pow,one_smul] at ht
  rw [sub_eq_zero.mp ht.symm,real_inner_smul_left,hab,mul_zero]

private theorem full_turn_unit_cross {n x : E3} (h : tubeCross n x ≠ 0) :
    ‖normalize (tubeCross n x)‖ = 1 ∧ ⟪n,normalize (tubeCross n x)⟫ = 0 := by
  refine ⟨norm_normalize h,?_⟩
  rw [NormedSpace.normalize,real_inner_smul_right,full_turn_cross_normal,mul_zero]

/-- A measurable angular direction with the exact speed identity, including
the zero-velocity orbits. -/
theorem full_turn_direction {S : Set E3} {N : E3 → E3}
    (hs : embedded_surface S) (h₀ : (0:E3) ∉ S) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x)) :
    ∃ v : E3 → E3, AEStronglyMeasurable v ((μ).restrict S) ∧
      (∀ x ∈ S, ‖v x‖ = 1 ∧ ⟪N x,v x⟫ = 0) ∧
      ∀ x ∈ S, Real.sqrt (1 - (⟪x,N x⟫/‖x‖)^2) • (‖x‖ • v x) = tubeCross (N x) x := by
  classical
  let c := EuclideanSpace.basisFun (Fin 3) ℝ
  let a := c 0
  let b := c 1
  have ha : ‖a‖ = 1 := c.orthonormal.1 0
  have hb : ‖b‖ = 1 := c.orthonormal.1 1
  have hab : ⟪a,b⟫ = 0 := c.orthonormal.2 (by decide : (0:Fin 3) ≠ 1)
  let W := fun p : E3 × E3 => tubeCross p.1 p.2
  let A := fun p : E3 × E3 => tubeCross p.1 a
  let V := fun p => if W p = 0 then (if A p = 0 then b else normalize (A p)) else normalize (W p)
  have hW : Measurable W :=
    ((tubeCrossL.continuous.comp continuous_fst).clm_apply continuous_snd).measurable
  have hA : Measurable A :=
    ((tubeCrossL.continuous.comp continuous_fst).clm_apply continuous_const).measurable
  have hV : Measurable V := Measurable.ite (measurableSet_eq_fun hW measurable_const)
    (Measurable.ite (measurableSet_eq_fun hA measurable_const) measurable_const
      (hA.norm.inv.smul hA)) (hW.norm.inv.smul hW)
  let v := fun x => V (N x,x)
  have hN := hc.aestronglyMeasurable (measurableSet_gap_surface hs) («μ» := μ)
  refine ⟨v,(hV.comp_aemeasurable
    (hN.prodMk continuous_id.aestronglyMeasurable).aemeasurable).aestronglyMeasurable,?_,?_⟩
  · intro x _
    by_cases hw : tubeCross (N x) x = 0
    · by_cases hx : tubeCross (N x) a = 0
      · have hv : v x = b := by simp only [v,V,W,A,hw,hx,ite_true]
        rw [hv]
        exact ⟨hb,full_turn_axis ha hab hx⟩
      have hv : v x = normalize (tubeCross (N x) a) := by
        simp only [v,V,W,A,hw,hx,ite_true,ite_false]
      rw [hv]
      exact full_turn_unit_cross hx
    have hv : v x = normalize (tubeCross (N x) x) := by simp only [v,V,W,hw,ite_false]
    rw [hv]
    exact full_turn_unit_cross hw
  intro x hx
  have hne : x ≠ 0 := fun h => h₀ (h ▸ hx)
  rw [smul_smul,full_turn_cross_norm hne (hn x hx).1]
  by_cases hw : tubeCross (N x) x = 0
  · rw [hw,norm_zero,zero_smul]
  have hv : v x = normalize (tubeCross (N x) x) := by simp only [v,V,W,hw,ite_false]
  rw [hv,norm_smul_normalize]

private theorem full_turn_radial_unit {n v : E3} (hn : ‖n‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪n,v⟫ = 0) : ‖-tubeCross n v‖ = 1 ∧ ⟪n,-tubeCross n v⟫ = 0 ∧
      tubeCross n (-tubeCross n v) = v := by
  refine ⟨?_,?_,?_⟩
  · rw [norm_neg]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [tubeCross_norm_sq,hn,hv,ho,one_pow,zero_pow (by decide : 2 ≠ 0),one_mul,sub_zero]
  · rw [inner_neg_right,full_turn_cross_normal,neg_zero]
  rw [← tubeCrossL_apply,map_neg,tubeCrossL_apply,tubeCross_cross,ho,
    real_inner_self_eq_norm_sq,hn,one_pow,one_smul,zero_smul,zero_sub,neg_neg]

private theorem full_turn_radial_identity {γ : ℝ} {n x v : E3} (hn : ‖n‖ = 1)
    (hγ : γ • (‖x‖ • v) = tubeCross n x) :
    γ • (‖x‖ • (-tubeCross n v)) = x - ⟪n,x⟫ • n := by
  have he := congrArg (tubeCrossL n) hγ
  rw [map_smul,map_smul,tubeCrossL_apply,tubeCrossL_apply,tubeCross_cross,
    real_inner_self_eq_norm_sq,hn,one_pow,one_smul] at he
  rw [smul_neg,smul_neg,he,neg_sub]

private theorem full_turn_radial_measurable {N v : E3 → E3} {ν : Measure E3}
    (hN : AEStronglyMeasurable N ν) (hv : AEStronglyMeasurable v ν) :
    AEStronglyMeasurable (fun x => -tubeCross (N x) (v x)) ν := by
  have hc : Continuous (fun p : E3 × E3 => tubeCrossL p.1 p.2) :=
    (tubeCrossL.continuous.comp continuous_fst).clm_apply continuous_snd
  exact (hc.comp_aestronglyMeasurable (hN.prodMk hv)).neg

/-- Recover the radial member of the oriented frame from its angular member.
The projected position identity also holds on the critical set. -/
theorem full_turn_frame {S : Set E3} {N : E3 → E3}
    (hs : embedded_surface S) (h₀ : (0:E3) ∉ S) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x)) :
    ∃ e v : E3 → E3, AEStronglyMeasurable e ((μ).restrict S) ∧
      AEStronglyMeasurable v ((μ).restrict S) ∧
      (∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0 ∧ tubeCross (N x) (e x) = v x) ∧
      (∀ x ∈ S, ‖v x‖ = 1 ∧ ⟪N x,v x⟫ = 0) ∧
      (∀ x ∈ S, Real.sqrt (1 - (⟪x,N x⟫/‖x‖)^2) • (‖x‖ • v x) = tubeCross (N x) x) ∧
      ∀ x ∈ S, Real.sqrt (1 - (⟪x,N x⟫/‖x‖)^2) • (‖x‖ • e x) = x - ⟪N x,x⟫ • N x := by
  obtain ⟨v,hv,ht,hγ⟩ := full_turn_direction hs h₀ hc hn
  have hN := hc.aestronglyMeasurable (measurableSet_gap_surface hs) («μ» := μ)
  refine ⟨_,v,full_turn_radial_measurable hN hv,hv,?_,ht,hγ,?_⟩
  · intro x hx
    exact full_turn_radial_unit (n := N x) (v := v x) (hn x hx).1 (ht x hx).1 (ht x hx).2
  intro x hx
  exact full_turn_radial_identity (n := N x) (v := v x) (x := x)
    (γ := Real.sqrt (1 - (⟪x,N x⟫/‖x‖)^2)) (hn x hx).1 (hγ x hx)

end RemovableSingularityLean.StableRemoval
