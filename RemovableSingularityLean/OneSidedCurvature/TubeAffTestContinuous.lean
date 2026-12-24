/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffTest
public import RemovableSingularityLean.OneSidedCurvature.TubeAffPatchJet
import RemovableSingularityLean.OneSidedCurvature.TubeAffFieldsContinuous
import RemovableSingularityLean.LocalGeometry.SVContinuity
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Continuity in the weak affine equation

§4. Both the shape and the projected component jet
are continuous in every oriented chart. The trace representation of
the potential does not require the chosen tangent frame to be continuous.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

private theorem tube_aff_continuous_on {T : Type*} [TopologicalSpace T] {g : E3 → T}
    (hcov : ∀ y ∈ M, ∃ p : SVPatch M N, y ∈ p.O)
    (hc : ∀ p : SVPatch M N, ContinuousOn (g ∘ p.X) (Disk p.r)) : ContinuousOn g M := by
  intro y hy
  obtain ⟨p,hp⟩ := hcov y hy
  obtain ⟨x,hx,rfl⟩ := show y ∈ p.X '' Disk p.r from p.hiso ▸ ⟨hy,hp⟩
  have hd : ContinuousAt (g ∘ p.X) (p.Q (p.X x)) := by
    rw [p.hinv x (ball_subset_closedBall hx)]
    exact (hc p).continuousAt (isOpen_ball.mem_nhds hx)
  refine (hd.comp p.hQ.continuous.continuousAt).continuousWithinAt
    |>.congr_of_eventuallyEq_of_mem ?_ hy
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (p.ho.mem_nhds hp)]
    with z hz hz'
  obtain ⟨w,hw,rfl⟩ := show z ∈ p.X '' Disk p.r from p.hiso ▸ ⟨hz,hz'⟩
  simp only [Function.comp_apply,p.hinv w (ball_subset_closedBall hw)]

local notation "a" => svShape M N

theorem tube_aff_test_continuous {L : ℝ} {e t : E3} {w : E3 → ℝ} {f : E3 → Fin 2 → E3}
    (hf : ∀ x ∈ B, ∀ n, n ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (he : ‖e‖ = 1) (ht : ‖t‖ = 1)
    (hw : ∀ x ∈ U, ContDiffAt ℝ 2 w (x - ⟪e,x⟫ • e))
    (hl : ∀ x ∈ U, ‖D w (x - ⟪e,x⟫ • e)‖ ≤ 1)
    (hm : ∀ x ∈ U, ‖D (D w) (x - ⟪e,x⟫ • e)‖ ≤ L)
    (hU : U ⊆ B) (hM : M ⊆ U)
    (hfoot : ∀ x ∈ M, x + (-graphHeight e w x) • e ∈ U)
    (hN : ContinuousOn N M) (hcov : ∀ y ∈ M, ∃ p : SVPatch M N, y ∈ p.O)
    (hdata : ∀ y ∈ M, ‖N y‖ = 1 ∧
      (∀ v w, ⟪a y v,w⟫ = ⟪v,a y w⟫) ∧ a y (N y) = 0 ∧
      Orthonormal ℝ (f y) ∧ (∀ i, ⟪N y,f y i⟫ = 0) ∧
      joCurvature F (y,N y) (f y) (fun i => a y (f y i)) = 0) :
    ContinuousOn (tubeAffTest F e t w M N f) M := by
  have hA : ContinuousOn a M := tube_aff_continuous_on hcov tube_aff_patch_shape
  have hjet : ContinuousOn (svJet M N (tubeComponent e t w N)) M :=
    tube_aff_continuous_on hcov fun p =>
      (tube_aff_patch_jet p t he (fun z hz => hw z (hM hz))).2.2
  have hR := tube_aff_fields_continuous hf he ht hw hl hm hU hM hfoot hN
    (fun y hy => (hdata y hy).1) hA
  have hreg (y) (hy : y ∈ M) := hf _ (hU (hM hy)) _
    (norm_ne_zero_iff.mp ((hdata y hy).1.trans_ne one_ne_zero))
  obtain ⟨hP,hq,_⟩ := sv_continuity hcov hreg hdata
  exact (((hP.clm_apply hjet.snd).sub hR.fst).clm_comp continuousOn_const).add
    ((hR.snd.sub (hq.mul hjet.fst)).smul continuousOn_const)

end RemovableSingularityLean.OneSidedCurvature
