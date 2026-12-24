/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVCover
public import RemovableSingularityLean.LocalGeometry.SVJetSum
public import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceSum
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.NormNum

/-!
# Local orientation and the surface differential of Lipschitz tests

§4. Choose the sign separately on each window. Neither the
relative differential after projection nor the sum rule uses a global
orientation.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory Filter LocalGeometry RemovalCriteria
open scoped ENNReal ContDiff Topology RealInnerProductSpace Manifold

variable {S W : Set E3} {u : E3 → ℝ} {N : E3 → E3}

local notation "μ" => surfaceMeasure E3

theorem higher_lip_cover (hs : embedded_surface S) (x : E3) (hx : x ∈ S) :
    ∃ (W : Set E3) (N : E3 → E3), IsOpen W ∧ x ∈ W ∧ ContinuousOn N (S ∩ W) ∧
      ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y) := by
  obtain ⟨f,hf⟩ := hs x hx
  obtain ⟨W,hw,ho,hx'⟩ := _root_.mem_nhds_iff.mp (gap_local_normal_eventually hf)
  refine ⟨W,gapLocalNormal f,ho,hx',fun _ hy => (hw hy.2).1.continuousAt.continuousWithinAt,?_⟩
  intro y hy
  obtain ⟨_,hn,hg,hd⟩ := hw hy.2
  exact ⟨hn,f,⟨hg.1.of_le (by norm_num),hg.2⟩,fun v => (hd v).mp⟩

theorem higher_lip_jet (hs : embedded_surface S) (ho : IsOpen W)
    {x : E3} (hx : x ∈ S ∩ W) (hn : euclideanUnitNormal S x (N x)) (u : E3 → ℝ) :
    (u x, gapBaseGradient S u x) = svJet (S ∩ W) N u x := by
  obtain ⟨f,hf,he⟩ := exists_tangent_equation hs hx.1
  obtain ⟨_,hn',_,hD⟩ := (gap_local_normal_eventually hf).self_of_nhds
  obtain ⟨hN,g,hg,hd⟩ := hn
  have hf' : defines_surface_at 1 f S x := ⟨hf.1.of_le (by norm_num),hf.2⟩
  have heq : N x = gapLocalNormal f x ∨ N x = -gapLocalNormal f x := by
    apply hf'.normal_eq_or_eq_neg hg hx.1 (ν := gapLocalNormal f x) (η := N x)
    · exact norm_tangentSpace_vectorSpace.trans hn'
    · exact norm_tangentSpace_vectorSpace.trans hN
    · rw [mfderiv_eq_fderiv]
      exact fun v => (hD v).mp
    · rw [mfderiv_eq_fderiv]
      exact hd
  rw [svJet,gapBaseGradient,he,NormedSpace.normalize_eq_self_of_norm_eq_one hn']
  rcases heq with heq|heq
  · rw [heq]
    simp only [gapTangentialGradient, gradientWithin, fderivWithin_inter (ho.mem_nhds hx.2)]
  · rw [heq,gapTangentialGradient_neg]
    simp only [gapTangentialGradient, gradientWithin, fderivWithin_inter (ho.mem_nhds hx.2)]

theorem higher_lip_sum {ι : Type*} [Fintype ι] {η : ι → E3 → ℝ} (hs : embedded_surface S)
    (hη : ∀ j, ∃ B, LipschitzOnWith B (η j) S) (he : ∀ y ∈ S, ∑ j, η j y = u y) :
    ∀ᵐ y ∂(μ).restrict S, (u y, gapBaseGradient S u y) =
      ∑ j, (η j y, gapBaseGradient S (η j) y) := by
  choose O N ho hx hc hn using fun x : S => higher_lip_cover hs x x.property
  apply ae_restrict_of_open_cover ho (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hx ⟨y,hy⟩⟩)
  intro x
  have ha := sv_jet_sum (u := u) (η := η) (sv_cover hs (ho x) (hc x) (hn x))
    (fun j => (hη j).imp fun _ h => h.mono inter_subset_left) (fun y hy => he y hy.1)
  filter_upwards [ha,ae_restrict_mem ((measurableSet_gap_surface hs).inter
    (ho x).measurableSet)] with y h hy
  simp_rw [higher_lip_jet hs (ho x) hy (hn x y hy)]
  exact h

end RemovableSingularityLean.OneSidedCurvature
