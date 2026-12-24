/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
public import RemovableSingularityLean.OneSidedCurvature.TubeTrace
public import RemovableSingularityLean.OneSidedCurvature.TubeRow
import RemovableSingularityLean.OneSidedCurvature.TubeAngularRow
import RemovableSingularityLean.OneSidedCurvature.TubeHeightJet
import RemovableSingularityLean.OneSidedCurvature.HigherPatchStability
import RemovableSingularityLean.LocalGeometry.JOEstimates
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The angular row controls the projected curvature

§4. Test the derivative formula on B T and use symmetry.
The reference-plane coordinates are the three ambient components
of the projected normal. This avoids differentiating any sign choice.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology MeasureTheory LocalGeometry FiniteGenus RemovalCriteria Metric
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ

theorem tube_angular_control {n T : E3} {L A : E3 →L[ℝ] E3} {δ : ℝ}
    (hδ : 0 ≤ δ) (hn : ‖n‖ = 1) (ht : ⟪n,T⟫ = 0)
    (hs : ∀ v w, ⟪A v,w⟫ = ⟪v,A w⟫)
    (he : ∀ t, ⟪n,t⟫ = 0 → |⟪L t,T⟫ - ⟪A t,T⟫| ≤ δ * ‖t‖) :
    let B := ((svProj n).comp A).comp (svProj n)
    ‖B T‖ ≤ ‖svProj n (ContinuousLinearMap.adjoint L T)‖ + δ := by
  intro B
  have ht' : svProj n T = T := by
    change T - ⟪n,T⟫ • n = T
    rw [ht,zero_smul,sub_zero]
  have hb : ⟪n,B T⟫ = 0 := tube_proj_tangent hn _
  have hb' : svProj n (B T) = B T := by
    change B T - ⟪n,B T⟫ • n = _
    rw [hb,zero_smul,sub_zero]
  have h₁ : ⟪A (B T),T⟫ = ‖B T‖ ^ 2 := by
    rw [hs,← real_inner_self_eq_norm_sq]
    conv => rhs; arg 2; change svProj n (A (svProj n T)); rw [ht']
    rw [tube_proj_inner,hb',real_inner_comm]
  have h₂ : ⟪L (B T),T⟫ = ⟪svProj n (ContinuousLinearMap.adjoint L T),B T⟫ := by
    rw [tube_proj_inner,hb',ContinuousLinearMap.adjoint_inner_left,real_inner_comm T]
  rcases (norm_nonneg (B T)).eq_or_lt with hz|hz
  · exact hz.symm.trans_le (add_nonneg (norm_nonneg _) hδ)
  have he' := (abs_le.mp (he (B T) hb)).1
  rw [h₁,h₂] at he'
  apply le_of_mul_le_mul_right _ hz
  linarith only [he',real_inner_le_norm (svProj n (ContinuousLinearMap.adjoint L T)) (B T)]

local notation "𝔹" => ball (0 : E3) 1

theorem tube_angular_bound {M l : ℝ} (hl : 0 < l) (hM : 0 ≤ M)
    {J : ℝ} (hJ : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ 𝔹, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ 𝔹, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ 𝔹, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ 𝔹, ∀ n : E3, ‖n‖ = 1 → ∀ v, ⟪n,v⟫ = 0 →
        l * ‖v‖ ^ 2 ≤ joP F (y,n) v v) →
      tubeChordBounds F J →
    ∀ {S U : Set E3} {e x : E3} {w : E3 → ℝ},
      let h := graphHeight e w
      let f := tubeTilt S e w x
      let N := leafNormal h
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖D w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖D (D w) (y - ⟪e,y⟫ • e)‖ ≤ M) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → stationary F S U →
      x ∈ S → x ∈ U → x + (-h x) • e ∈ U →
      ∃ g : E3 → ℝ,
        let n := leafNormal g x
        let v := fun y => svProj (N y) (leafNormal g y)
        let L := (svProj n).comp (ContinuousLinearMap.adjoint (D v x))
        defines_surface_at 2 g S x ∧ ‖n‖ = 1 ∧
        ∀ T : E3, ‖T‖ = 1 → ⟪n,T⟫ = 0 → ⟪N x,T⟫ = 0 →
          tubeDefect S N (tubeReference e w) x ≤ C * (‖L T‖ + f + |h x|) := by
  obtain ⟨K,hK,ht⟩ := tube_trace_uniform hl hM hJ
  obtain ⟨R,hR,hr⟩ := tube_row hl hJ.le
  refine ⟨2 * (4 * M + R * (1 + 8 * M + K)),by positivity,?_⟩
  intro F hb hh hf hell hjet
    S U e x w h f N ho hu he hw hd hm href hs hstat hx hxU hyU
  obtain ⟨g,hg,hn,_,hclose,hdef,hproj,_,htr⟩ :=
    ht hb hh hf hjet ho hu he hw hd hm href hs hstat hx hxU hyU
  let n := leafNormal g x
  let A := (D (leafNormal g) x).comp (svProj n)
  let A₀ := tubeReference e w x
  let B := ((svProj n).comp (A - A₀)).comp (svProj n)
  let v := fun y => svProj (N y) (leafNormal g y)
  let L := (svProj n).comp (ContinuousLinearMap.adjoint (D v x))
  refine ⟨g,hg,hn,?_⟩
  intro T hT hnT hNT
  obtain ⟨hc,hv,hD,_⟩ := tube_height_jet he hw hd hm hxU
  have hp : gradient g x ≠ 0 := by
    intro hz
    have hh' : ‖leafNormal g x‖ = 1 := hn
    simp [leafNormal,hz] at hh'
  have hA : ∀ a b, ⟪A a,b⟫ = ⟪a,A b⟫ :=
    tube_shape_symmetric (contMDiffAt_iff_contDiffAt.mp hg.1) hp
  have hA₀ : ∀ a b, ⟪A₀ a,b⟫ = ⟪a,A₀ b⟫ :=
    tube_shape_symmetric hc (norm_pos_iff.mp (zero_lt_one.trans_le hv.1))
  have hs' (a b) : ⟪(A - A₀) a,b⟫ = ⟪a,(A - A₀) b⟫ := by
    simp only [sub_apply,inner_sub_left,inner_sub_right,hA,hA₀]
  have hfx : 0 ≤ f := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have he' : ‖B T‖ ≤ ‖L T‖ + 8 * M * f := by
    refine tube_angular_control (by positivity) hn hnT hs' ?_
    exact fun _ ht' => tube_angular_row hg he hc hv hD hclose hT hNT ht'
  have hxB : x ∈ 𝔹 := closedBall_subset_ball (by norm_num) (hu hxU)
  have hf' := hf x hxB n (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  have hj' : ‖joP F (x,n)‖ ≤ J := by
    refine ContinuousLinearMap.opNorm_le_bound _ hJ.le fun a =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
    rw [Real.norm_eq_abs]
    exact joP_bound hf'
      (hjet x (hu hxU) n (by rw [hn]; constructor <;> norm_num)).2.1 a b
  obtain ⟨hz,_,hsym⟩ := tube_project_symmetric hn hA hA₀
  have hrow := hr hn hT hnT hz hsym hj' (hell x hxB n hn)
  have hB : ‖B‖ ≤ R * (‖L T‖ + 8 * M * f + K * (f + |h x|)) :=
    hrow.trans (mul_le_mul_of_nonneg_left (add_le_add he' htr) hR.le)
  have ha : ‖A - A₀‖ ≤ 4 * M * f + ‖B‖ :=
    (norm_le_norm_sub_add _ B).trans (add_le_add_left
      ((norm_sub_rev _ B).trans_le hproj) _)
  let Q := ‖L T‖ + f + |h x|
  have h₁ : f ≤ Q := by unfold Q; linarith only [norm_nonneg (L T),abs_nonneg (h x)]
  have h₂ : ‖L T‖ ≤ Q := by unfold Q; linarith only [hfx,abs_nonneg (h x)]
  have h₃ : f + |h x| ≤ Q := by unfold Q; linarith only [norm_nonneg (L T)]
  rw [hdef]
  refine (tube_distance_le A A₀).trans ?_
  have h₄ : ‖B‖ ≤ R * (Q + 8 * M * Q + K * Q) := by
    refine hB.trans ?_
    gcongr
  change _ ≤ 2 * (4 * M + R * (1 + 8 * M + K)) * Q
  linarith only [ha,h₄,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4 * M)]

end RemovableSingularityLean.OneSidedCurvature
