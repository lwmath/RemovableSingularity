/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeCover
public import RemovableSingularityLean.Weights.BandGraphFoot
public import RemovableSingularityLean.OneSidedCurvature.HigherChartArea
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrating the complete vertical fibers of a cube

§6. Keep the surface Jacobian and the conversion from
Hausdorff measure to planar volume. Membership in the half-open cube
is tested separately at each graph point, including boundary atoms.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory OneSidedCurvature LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "B" => ball (0:Plane) (1/4)

theorem band_cube_area {S : Set E3} {c e : E3} {a L p t : ℝ} {u : Fin 3 → ℝ}
    {j : Plane →ₗᵢ[ℝ] E3} {v : ℝ → Plane → ℝ}
    (hs : embedded_surface S) (ha : 0 < a) (h : bandCommonList S c e a L j v)
    (hcover : ∀ z ∈ S, bandCube p t u z = bandCube p t u c →
      ∃ s ∈ bandAtoms S c e L, |s| ≤ L/8 ∧
        ∃ y ∈ B, c + a • (j y + v s y • e) = z) :
    let Q := bandCube p t u
    let V := {z | Q z = Q c}
    let X := fun s y => c + a • (j y + v s y • e)
    let I := h.2.2.1.toFinset
    ∀ f : E3 → ℝ, IntegrableOn f (S ∩ V) (surfaceMeasure E3) →
      let g := fun y => ∑ s ∈ I.filter (fun s => Q (X s y) = Q c),
        joArea (X s) y * f (X s y)
      IntegrableOn g B ∧ (∫ z in S ∩ V, f z ∂surfaceMeasure E3) =
        svAreaFactor * ∫ y in B, g y := by
  classical
  intro Q V X I f hf g
  let F := V.indicator f
  let A := fun s => X s '' B
  let W := ⋃ s ∈ I, A s
  have hV : MeasurableSet V := measurableSet_eq_fun (band_cube_measurable p t u)
    measurable_const
  have hF : IntegrableOn F S (surfaceMeasure E3) := by
    apply (integrable_indicator_iff hV).mpr
    rwa [IntegrableOn,Measure.restrict_restrict hV,inter_comm]
  have hI (s) (hs : s ∈ I) : s ∈ bandAtoms S c e L := h.2.2.1.mem_toFinset.mp hs
  have hh (s) (hs : s ∈ I) := (h.2.2.2.2.2.2.1 s (hI s hs)).1
  have hm (s) (hs : s ∈ I) : A s ⊆ S := by
    rintro _ ⟨y,hy,rfl⟩
    exact ((hh s hs).2.2 y (ball_subset_ball (by norm_num) hy)).1
  have hsub : W ⊆ S := iUnion₂_subset hm
  have hzero (z) (hz : z ∈ S \ W) : F z = 0 := by
    refine indicator_of_notMem ?_ _
    intro hv
    obtain ⟨s,hs,_,y,hy,hy'⟩ := hcover z hz.1 hv
    exact hz.2 (mem_iUnion₂.mpr ⟨s,h.2.2.1.mem_toFinset.mpr hs,y,hy,hy'⟩)
  let R := a⁻¹ • j.toContinuousLinearMap.adjoint
  have hq (s y) : R (X s y - c) = y := band_graph_coord ha h.2.1 (v s) c y
  have hxy (s t y z) (he : X s y = X t z) : y = z :=
    (hq s y).symm.trans ((congrArg (fun w => R (w-c)) he).trans (hq t z))
  have hinj (s) : InjOn (X s) B := fun y _ z _ => hxy s s y z
  have hdis : (↑I : Set ℝ).PairwiseDisjoint A := by
    intro s hs' t ht hne
    refine disjoint_left.mpr ?_
    rintro _ ⟨y,hy,rfl⟩ ⟨z,_,he⟩
    obtain rfl := hxy t s z y he
    have H := congrArg (fun w : E3 => ⟪e,w-c⟫) he
    have hj : ⟪e,j z⟫ = 0 := (h.2.1 _).mpr ⟨z,rfl⟩
    simp only [X,add_sub_cancel_left,real_inner_smul_right,inner_add_right,hj,
      real_inner_self_eq_norm_sq,h.1,one_pow,mul_one,zero_add] at H
    exact hne ((h.2.2.2.2.2.2.2 _ (ball_subset_ball (by norm_num) hy)).injOn
      (hI s hs') (hI t ht) (mul_left_cancel₀ ha.ne' H.symm))
  have hc (s) (hs : s ∈ I) (y) (hy : y ∈ B) : ContDiffAt ℝ 2 (X s) y :=
    by
      have hv : ContDiffAt ℝ 2 (fun z => v s z • e) y :=
        ((hh s hs).1 _ (ball_subset_ball (by norm_num) hy)).smul
          (show ContDiffAt ℝ 2 (fun _ : Plane => e) y from contDiffAt_const)
      exact contDiffAt_const.add ((j.toContinuousLinearMap.contDiff.contDiffAt.add hv).const_smul a)
  have hA (s) (hs : s ∈ I) : MeasurableSet (A s) :=
    measurableSet_ball.image_of_continuousOn_injOn
      (fun y hy => (hc s hs y hy).continuousAt.continuousWithinAt) (hinj s)
  have hi (s) (hs : s ∈ I) := hF.mono_set (hm s hs)
  let G := fun s y => joArea (X s) y * F (X s y)
  have H (s) (hs : s ∈ I) : IntegrableOn (G s) B ∧
      (∫ z in A s, F z ∂surfaceMeasure E3) = svAreaFactor * ∫ y in B, G s y :=
    sv_area_open isOpen_ball (hc s hs) (fun y hy => Function.LeftInverse.injective
      (higher_projection_deriv (Q := R) (x := c) (hc s hs) (fun y _ => hq s y) y hy))
      (hinj s) (hi s hs)
  have hg : g = fun y => ∑ s ∈ I, G s y := by
    funext y
    unfold g
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hz : Q (X s y) = Q c
    · rw [ite_eq_left hz]
      exact congrArg (_ * ·) (indicator_of_mem (show X s y ∈ V from hz) f).symm
    rw [ite_eq_right hz]
    unfold G F
    rw [indicator_of_notMem (show X s y ∉ V from hz),mul_zero]
  rw [hg]
  refine ⟨integrable_finsetSum _ (fun s hs => (H s hs).1),?_⟩
  rw [← setIntegral_indicator hV]
  change (∫ z in S, F z ∂surfaceMeasure E3) = _
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_gap_surface hs) hsub hzero,
    integral_biUnion_finset I hA hdis hi,integral_finsetSum _ (fun s hs => (H s hs).1),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs => (H s hs).2

end RemovableSingularityLean.Weights
