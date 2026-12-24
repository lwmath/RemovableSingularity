/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialWeighted
public import RemovableSingularityLean.StableRemoval.RadialPhysical
public import RemovableSingularityLean.StableRemoval.FullTurnLimit
import RemovableSingularityLean.RemovalCriteria.WhiteData
import RemovableSingularityLean.LocalGeometry.SVLimit
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.RemovalCriteria.PlaneWindow
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Square integrability in the measurable polar frame

§7. Only the product of the test with the field
has to extend continuously. At critical levels the two frame
coordinates are merely measurable, while their squared norm
is the continuous, frame-independent Hessian pairing.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory Asymptotics
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux Weights
open scoped Real ContDiff RealInnerProductSpace Matrix

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => radialMeasure
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ

private theorem radial_weighted_measurable {F : E3 → E3 → ℝ} {S : Set E3}
    {N e V : E3 → E3} {f : E3 → ℝ} (hS : MeasurableSet S)
    (hc : ContinuousOn N S) (hme : AEStronglyMeasurable e ((μ).restrict S))
    (hP : ContinuousOn (fun x => joP F (x,N x)) S)
    (hv : ContinuousOn (fun x => f x • V x) S) :
    AEStronglyMeasurable (radialWeighted F N (fun x => fluxOrientedFrame (N x) (e x)) f V)
      ((μ).restrict S) := by
  let ν := (μ).restrict S
  let E := fun x => fluxOrientedFrame (N x) (e x)
  let P := fun x => frameHessian (F x) (N x) (E x)
  let w := fun x => f x • V x
  let u := fun x i => ⟪E x i,w x⟫
  have he (i) : AEStronglyMeasurable (fun x => E x i) ν := by
    fin_cases i
    · exact hme
    have ht : Continuous (fun q : E3 × E3 => tubeCross q.1 q.2) :=
      (tubeCrossL.continuous.comp continuous_fst).clm_apply continuous_snd
    exact ht.comp_aestronglyMeasurable ((hc.aestronglyMeasurable hS).prodMk hme)
  have hp (i j) : AEMeasurable (fun x => P x i j) ν := by
    have ht : Continuous (fun q : Bilin × (E3 × E3) => q.1 q.2.1 q.2.2) :=
      (continuous_fst.clm_apply continuous_snd.fst).clm_apply continuous_snd.snd
    exact (ht.comp_aestronglyMeasurable ((hP.aestronglyMeasurable hS).prodMk
      ((he i).prodMk (he j)))).aemeasurable
  have hu (i) : AEMeasurable (fun x => u x i) ν :=
    (he i).aemeasurable.inner (𝕜 := ℝ) (hv.aemeasurable hS)
  have hd : AEMeasurable (fun x => Real.sqrt (P x).det) ν := by
    simp only [Matrix.det_fin_two]
    exact (((hp 0 0).mul (hp 1 1)).sub ((hp 0 1).mul (hp 1 0))).sqrt
  have ht : AEMeasurable (fun x => (P x).trace) ν := by
    simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two]
    exact (hp 0 0).add (hp 1 1)
  have hb (i j) : AEMeasurable (fun x => higherRoot (P x) i j) ν := by
    simp only [higherRoot,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    exact ((ht.add (aemeasurable_const.mul hd)).sqrt.inv).mul
      ((hp i j).add (hd.mul aemeasurable_const))
  have hm : AEMeasurable (fun x => higherRoot (P x) *ᵥ u x) ν := by
    apply AEMeasurable.of_eval
    intro i
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    exact ((hb i 0).mul (hu 0)).add ((hb i 1).mul (hu 1))
  have hc' : Continuous (fun z : Fin 2 → ℝ => (WithLp.toLp 2 z : Plane)) :=
    PiLp.continuous_toLp _ _
  refine (hc'.comp_aestronglyMeasurable hm.aestronglyMeasurable).congr
    (Eventually.of_forall fun x => ?_)
  ext i
  simp only [radialWeighted,P,E,u,w,real_inner_smul_right,
    PiLp.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,
    Fin.sum_univ_two]
  ring

theorem radial_weighted_mem {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S : Set E3} {N e : E3 → E3}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (he : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0)
    (hme : AEStronglyMeasurable e ((μ).restrict S))
    {V : E3 → E3} {f : E3 → ℝ} (ht : ∀ x ∈ S, ⟪N x,V x⟫ = 0)
    (hk : HasCompactSupport (S.domRestrict f)) (hv : ContinuousOn (fun x => f x • V x) S) :
    MemLp (radialWeighted F N (fun x => fluxOrientedFrame (N x) (e x)) f V)
      2 ((μ).restrict S) := by
  let P := fun x => joP F (x,N x)
  let E := fun x => fluxOrientedFrame (N x) (e x)
  let w := fun x => f x • V x
  let Y := radialWeighted F N E f V
  let v := fun x => P x (w x) (w x)
  have hS := measurableSet_gap_surface hs
  have hg (x) (hx : x ∈ S) :=
    hf x (hp.1 hx).1 (N x) (norm_ne_zero_iff.mp ((hn x hx).1.trans_ne one_ne_zero))
  have hP : ContinuousOn P S := by
    intro x hx
    have h : ContDiffAt ℝ 1 (joP F) (x,N x) := (white_coefficients_smooth (hg x hx)).fst
    exact h.continuousAt.comp_continuousWithinAt (f := fun z => (z,N z))
      (continuousWithinAt_id.prodMk (hc x hx))
  have hm : AEStronglyMeasurable Y ((μ).restrict S) :=
    radial_weighted_measurable hS hc hme hP hv
  have hc' : ContinuousOn v S := (hP.clm_apply hv).clm_apply hv
  have heq (x) (hx : x ∈ S) : ‖Y x‖^2 = v x := by
    have hu := (hn x hx).1
    obtain ⟨ho,hu'⟩ := flux_oriented_frame hu (he x hx).1 (he x hx).2
    have hh := radial_weighted_point (F := F) (n := N) (e := E) («U» := V) (V := V)
      (x := x) hL (hg x hx) (hell x (hp.1 hx).1 _ hu).2.2 hu ho hu' (ht x hx) (ht x hx) f
    rw [← real_inner_self_eq_norm_sq,hh]
    simp only [v,w,P,map_smul,smul_apply,smul_eq_mul,sq,mul_assoc]
  let k := (Subtype.val : S → E3) '' tsupport (S.domRestrict f)
  have hk' : IsCompact k := hk.isCompact.image continuous_subtype_val
  have hks : k ⊆ S := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have harea : surfaceMeasure E3 k < ⊤ := by
    refine finite_area_of_compact_c1 ?_ hk' hks
    intro x hx
    obtain ⟨g,hg⟩ := hs x hx
    exact ⟨g,hg.1.of_le (by norm_num),hg.2⟩
  have hi : IntegrableOn v k μ := by
    apply ((full_turn_radial_change hk'.measurableSet _).1).mpr
    have hrad : ContinuousOn (fun x : E3 => ‖x‖^(-2:ℝ)) k :=
      continuous_norm.continuousOn.rpow_const
        (fun _ hx => .inl (norm_ne_zero_iff.mpr (hp.1 (hks hx)).2))
    exact sv_integrable hk'.measurableSet harea (hrad.mul (hc'.mono hks))
      hk' (Subset.refl _) (fun _ hx _ => hx)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine (hi.integrable_indicator hk'.measurableSet).integrableOn.congr ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  rw [heq x hx]
  by_cases h : x ∈ k
  · exact indicator_of_mem h _
  have hx' : f x = 0 := by
    by_contra h'
    exact h ⟨⟨x,hx⟩,subset_tsupport (S.domRestrict f) h',rfl⟩
  simp [h,v,w,hx']

end RemovableSingularityLean.StableRemoval
