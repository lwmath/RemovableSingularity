/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffTransfer
import RemovableSingularityLean.LocalGeometry.SVJetSum
import RemovableSingularityLean.LocalGeometry.LogGapSurfacePartition

/-!
# Summing the affine equation over a surface window

§4. Decompose a compactly supported Lipschitz test
among paired charts. The first-order functional on the value and
gradient is linear at each point, so all partition derivatives cancel.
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

theorem tube_aff_glue (hm : MeasurableSet M) (J : E3 → Jet →L[ℝ] ℝ)
    (hcov : ∀ y ∈ M, ∃ p : SVPatch M N, y ∈ p.O ∧ ContinuousOn (J ∘ p.X) (Disk p.r) ∧
      ∀ v : Plane → ℝ, ContDiff ℝ 1 v → HasCompactSupport v → tsupport v ⊆ Disk p.r →
        (∫ x in Disk p.r, joArea p.X x * J (p.X x) (v x,svGrad p.X v x)) = 0)
    {u : E3 → ℝ} (hu : HasCompactSupport (M.domRestrict u)) (hl : ∃ C, LipschitzOnWith C u M) :
    IntegrableOn (fun y => J y (svJet M N u y)) M μ ∧
      (∫ y in M, J y (svJet M N u y) ∂μ) = 0 := by
  classical
  choose p hp hc he using fun y : M => hcov y y.property
  have hsub : M ⊆ ⋃ y : M, (p y).O :=
    fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hp ⟨z,hz⟩⟩
  obtain ⟨_,hL⟩ := hl
  obtain ⟨s,η,hη,hk⟩ := exists_gap_surface_partition (fun y => (p y).ho) hsub hL hu
  let V := fun j y => J y (svJet M N (η j) y)
  have hloc (j : s) : IntegrableOn (V j) M μ ∧ (∫ y in M, V j y ∂μ) = 0 := by
    obtain ⟨hLip,k,hcomp,hks,hz⟩ := hk j
    exact tube_aff_transfer (p j.val) hm J (hc j.val) (he j.val) hcomp hks hz hLip
  have hsum := sv_jet_sum (M := M) (N := N)
    (fun z hz => ⟨p ⟨z,hz⟩,hp ⟨z,hz⟩⟩) (fun j => (hk j).1) hη
  have heq : (fun y => J y (svJet M N u y)) =ᵐ[(μ).restrict M] fun y => ∑ j, V j y := by
    filter_upwards [hsum] with y hy
    rw [hy,map_sum]
  have hi : ∀ j ∈ Finset.univ, Integrable (V j) ((μ).restrict M) := fun j _ => (hloc j).1
  refine ⟨(integrable_finsetSum _ hi).congr heq.symm,(integral_congr_ae heq).trans ?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_eq_zero fun j _ => (hloc j).2

end RemovableSingularityLean.OneSidedCurvature
