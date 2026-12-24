/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeTraceDifference
public import RemovableSingularityLean.OneSidedCurvature.TubeTraceAlign
public import RemovableSingularityLean.OneSidedCurvature.WeightReference
import RemovableSingularityLean.OneSidedCurvature.TubeHeightJet
import RemovableSingularityLean.OneSidedCurvature.TubeReferenceDiv
import RemovableSingularityLean.OneSidedCurvature.TubeProjection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Projected shape and trace estimates on the actual stationary pair

§4. Choose the surface equation so that its normal is
aligned with the upward normal. At a tie it must also realize the
chosen shape defect. The projection error is estimated in both
operator and Hilbert–Schmidt norms.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology MeasureTheory LocalGeometry FiniteGenus RemovalCriteria Metric
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ

local notation "𝔹" => ball (0 : E3) 1

theorem tube_distance_le (A T : E3 →L[ℝ] E3) :
    tubeDistance A T 1 ≤ 2 * ‖A - T‖ := by
  unfold tubeDistance
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have hb (i : Fin 3) : ‖A (b₃ i) - (1:ℝ) • T (b₃ i)‖ ^ 2 ≤ ‖A - T‖ ^ 2 := by
    rw [one_smul]
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [sub_apply,(b₃).orthonormal.1 i,mul_one] using (A - T).le_opNorm (b₃ i)
  refine (Finset.sum_le_sum (fun i _ => hb i)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  nlinarith [sq_nonneg ‖A - T‖]

theorem tube_trace_uniform {M l : ℝ} (hl : 0 < l) (hM : 0 ≤ M) {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ 𝔹, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ 𝔹, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ 𝔹, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      tubeChordBounds F J₀ → ∀ {S U : Set E3} {e x : E3} {w : E3 → ℝ},
      let h := graphHeight e w
      let f := tubeTilt S e w x
      let N := leafNormal h
      let T := tubeReference e w x
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖D w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖D (D w) (y - ⟪e,y⟫ • e)‖ ≤ M) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → stationary F S U →
      x ∈ S → x ∈ U → x + (-h x) • e ∈ U →
      ∃ g : E3 → ℝ,
        let n := leafNormal g x
        let A := (D (leafNormal g) x).comp (svProj n)
        let B := ((svProj n).comp (A - T)).comp (svProj n)
        defines_surface_at 2 g S x ∧ ‖n‖ = 1 ∧ 0 ≤ ⟪n,N x⟫ ∧ ‖n - N x‖ ≤ 2 * f ∧
        tubeDefect S N (tubeReference e w) x = tubeDistance A T 1 ∧
        ‖B - (A - T)‖ ≤ 4 * M * f ∧ tubeDistance B (A - T) 1 ≤ 8 * M * f ∧
        |∑ i, joP F (x,n) (B (b₃ i)) (b₃ i)| ≤ C * (f + |h x|) := by
  obtain ⟨L,hL,hest⟩ := tube_trace_difference hM hJ₀
  refine ⟨L * 2,by positivity,?_⟩
  intro F hb hh hf hjet S U e x w h f N T ho hu he hw hd hm href hs hstat hx hxU hyU
  have hB : U ⊆ 𝔹 := hu.trans (closedBall_subset_ball (by norm_num))
  have hf' (z) (hz : z ∈ 𝔹) v (hv : v ≠ 0) : ContDiffAt ℝ 2 (Function.uncurry F) (z,v) :=
    (hf z hz v hv).of_le (by norm_num)
  let y := x + (-h x) • e
  obtain ⟨hc,hv,hD,htrans⟩ := tube_height_jet he hw hd hm hxU
  have hdx := hc.differentiableAt (by decide)
  have hN : ‖N x‖ = 1 := (graph_height_reference_normal he hdx).2.2.2.1
  obtain ⟨g,hg,hn,ha,hclose,hdef⟩ := tube_trace_align hs hx he hdx (tubeReference e w)
  let n := leafNormal g x
  let A := (D (leafNormal g) x).comp (svProj n)
  let B := ((svProj n).comp (A - T)).comp (svProj n)
  obtain ⟨_,htan,ht⟩ := tube_shape_norm hc hv.1
  have hT : ‖T‖ ≤ M := ht.trans hD
  have hag := gap_local_normal_eventually hg
  have hdn : DifferentiableAt ℝ (leafNormal g) x :=
    hag.self_of_nhds.1.differentiableAt one_ne_zero
  have hoA (v) : ⟪n,A v⟫ = 0 :=
    tube_unit_derivative hdn (hag.mono (fun _ hz => hz.2.1)) _
  have hnA : A n = 0 := by
    change D (leafNormal g) x (n - ⟪n,n⟫ • n) = 0
    rw [real_inner_self_eq_norm_sq,show ‖n‖ = 1 from hn,one_pow,one_smul,sub_self,map_zero]
  have hproj : ‖B - (A - T)‖ ≤ 4 * M * f := by
    refine (tube_projection hn hnA hoA (tubeReference_normal he hdx) htan).trans ?_
    have h₁ : 2 * ‖T‖ ≤ 2 * M := by gcongr
    exact (mul_le_mul h₁ hclose (norm_nonneg _) (by positivity)).trans_eq (by ring)
  refine ⟨g,hg,hn,ha,hclose,hdef,hproj,(tube_distance_le B (A - T)).trans ?_,?_⟩
  · linarith only [hproj]
  have hz : h y = 0 := (graphHeight_translate he w x (-h x)).trans (add_neg_cancel _)
  have hNy : N y = N x := congrArg NormedSpace.normalize (htrans (-h x)).1
  have hTy : tubeReference e w y = T := tubeReference_translate he w x (-h x)
  obtain ⟨hcy,hvy,_⟩ := tube_height_jet he hw hd hm hyU
  have hdy : DifferentiableAt ℝ N y := (tube_shape_norm hcy hvy.1).1
  have eqx := tube_patch_div hl hb hh hf' hs ho hstat hx hxU (hB hxU) hg
  have eqy := (tube_reference_zero hl hb hh hf' ho he hw hd href hyU (hB hyU) hz).1
  have hnx : n ≠ 0 := norm_ne_zero_iff.mp (by rw [show ‖n‖ = 1 from hn]; norm_num)
  have hny : N y ≠ 0 := norm_ne_zero_iff.mp (by rw [hNy,hN]; norm_num)
  rw [tube_trace_div (hf x (hB hxU) _ hnx) (hh x (hB hxU)) hdn] at eqx
  rw [tube_trace_div (hf y (hB hyU) _ hny) (hh y (hB hyU)) hdy] at eqy
  change joH F (y,N y) + (∑ i, joP F (y,N y) (tubeReference e w y (b₃ i)) (b₃ i)) = 0 at eqy
  rw [hNy,hTy] at eqy
  refine (hest hf hh hjet (hu hxU) (hu hyU) hn hN ha hT eqx eqy).trans ?_
  have hdist : ‖x - y‖ = |h x| := by
    rw [norm_sub_rev,show y - x = (-h x) • e by unfold y; abel,
      norm_smul,he,mul_one,Real.norm_eq_abs,abs_neg]
  rw [hdist,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hL.le
  change ‖n - N x‖ ≤ 2 * f at hclose
  linarith only [hclose,abs_nonneg (h x)]

theorem tube_trace {F : E3 → E3 → ℝ} {M l : ℝ} (hl : 0 < l) (hM : 0 ≤ M)
    (hb : ∀ y ∈ 𝔹, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ 𝔹, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ 𝔹, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S U : Set E3} {e x : E3} {w : E3 → ℝ},
      let h := graphHeight e w
      let f := tubeTilt S e w x
      let N := leafNormal h
      let T := tubeReference e w x
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖D w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖D (D w) (y - ⟪e,y⟫ • e)‖ ≤ M) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → stationary F S U →
      x ∈ S → x ∈ U → x + (-h x) • e ∈ U →
      ∃ g : E3 → ℝ,
        let n := leafNormal g x
        let A := (D (leafNormal g) x).comp (svProj n)
        let B := ((svProj n).comp (A - T)).comp (svProj n)
        defines_surface_at 2 g S x ∧ ‖n‖ = 1 ∧ 0 ≤ ⟪n,N x⟫ ∧ ‖n - N x‖ ≤ 2 * f ∧
        tubeDefect S N (tubeReference e w) x = tubeDistance A T 1 ∧
        ‖B - (A - T)‖ ≤ 4 * M * f ∧ tubeDistance B (A - T) 1 ≤ 8 * M * f ∧
        |∑ i, joP F (x,n) (B (b₃ i)) (b₃ i)| ≤ C * (f + |h x|) := by
  obtain ⟨J₀,hJ₀,hjet⟩ := tube_chord_bounds_exists hf
  obtain ⟨C,hC,h⟩ := tube_trace_uniform hl hM hJ₀
  exact ⟨C,hC,h hb hh hf hjet⟩

end RemovableSingularityLean.OneSidedCurvature
