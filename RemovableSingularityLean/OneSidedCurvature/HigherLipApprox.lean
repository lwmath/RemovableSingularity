/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLipLocal
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.LocalGeometry.LogGapSurfacePartition
import RemovableSingularityLean.OneSidedCurvature.MassCutoff
import RemovableSingularityLean.LocalGeometry.SVApprox
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology

/-!
# Compact Lipschitz speeds without a global normal

§4. Choose a finite partition relative to the compact support.
The jets of the approximants add pointwise, and those of the original
pieces add almost everywhere.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory Filter LocalGeometry RemovalCriteria
open scoped ENNReal ContDiff Topology RealInnerProductSpace Manifold

variable {S U W K : Set E3} {u : E3 → ℝ} {N : E3 → E3}

local notation "μ" => surfaceMeasure E3

private theorem smooth_sum_jet {ι : Type*} [Fintype ι] {v : ι → E3 → ℝ}
    (hs : embedded_surface S) {x : E3} (hx : x ∈ S) (hv : ∀ i, ContDiff ℝ 1 (v i)) :
    ((∑ i, v i x),gapBaseGradient S (fun y => ∑ i, v i y) x) =
      ∑ i, (v i x, gapBaseGradient S (v i) x) := by
  obtain ⟨g,hg⟩ := hs x hx
  have hd : ∀ i ∈ Finset.univ, DifferentiableAt ℝ (v i) x :=
    fun i _ => (hv i).differentiable one_ne_zero _
  have h : gradient (fun y => ∑ i, v i y) x = ∑ i, gradient (v i) x := by
    simp only [gradient, fderiv_fun_sum hd, map_sum]
  apply Prod.ext
  · simp only [Prod.fst_sum]
  simp only [Prod.snd_sum, higher_gradient_local hs hx hg (DifferentiableAt.fun_sum hd),
    higher_gradient_local hs hx hg ((hv _).differentiable one_ne_zero _), h,
    Finset.sum_sub_distrib, inner_sum, Finset.sum_smul]

theorem higher_lip_approx (hs : embedded_surface S) (ho : IsOpen U) (hu : S ⊆ U)
    (hl : ∃ B, LipschitzOnWith B u S) (hc : HasCompactSupport (S.domRestrict u)) :
    ∃ (v : ℕ → E3 → ℝ) (K : Set E3) (B : ℝ), IsCompact K ∧ K ⊆ S ∧
      (∀ n, ContDiff ℝ 1 (v n) ∧ HasCompactSupport (v n) ∧ tsupport (v n) ⊆ U) ∧
      (∀ n, ∀ x ∈ S, x ∉ K → v n x = 0) ∧
      (∀ n, ∀ x ∈ S, |v n x| ≤ B ∧ ‖gapBaseGradient S (v n) x‖ ≤ B) ∧
      ∀ᵐ x ∂(μ).restrict S, Tendsto (fun n => (v n x, gapBaseGradient S (v n) x))
        atTop (𝓝 (u x, gapBaseGradient S u x)) := by
  classical
  choose O N hO hx hN hn using fun x : S => higher_lip_cover hs x x.property
  obtain ⟨_,hL⟩ := hl
  obtain ⟨I,η,hsum,hη⟩ := exists_gap_surface_partition hO
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hx ⟨y,hy⟩⟩) hL hc
  choose v K C h using fun j : I => (hη j).2.elim fun _ h =>
    higher_lip_local hs ho hu (hO j.val) (hN j.val) (hn j.val)
      (hη j).1 h.1 h.2.1 h.2.2
  let V := fun n x => ∑ j, v j n x
  have hd j n := (h j).2.2.1 n
  have he (n) (x) (hx : x ∈ S) :
      (V n x, gapBaseGradient S (V n) x) = ∑ j, (v j n x, gapBaseGradient S (v j n) x) :=
    smooth_sum_jet (v := fun j => v j n) hs hx (fun j => (hd j n).1)
  refine ⟨V,⋃ j, K j,∑ j, C j,isCompact_iUnion (fun j => (h j).1),
    iUnion_subset (fun j => (h j).2.1),?_,?_,?_,?_⟩
  · intro n
    have hsub : tsupport (V n) ⊆ ⋃ j, tsupport (v j n) := by
      apply closure_minimal _ (isClosed_iUnion_of_finite fun j => isClosed_tsupport _)
      intro x hx'
      by_contra ht
      exact hx' (Finset.sum_eq_zero fun j _ =>
        image_eq_zero_of_notMem_tsupport (fun hj => ht (mem_iUnion.mpr ⟨j,hj⟩)))
    exact ⟨ContDiff.sum (f := fun j => v j n) fun j _ => (hd j n).1,
      (isCompact_iUnion (fun j => (hd j n).2.1.isCompact)).of_isClosed_subset
        (isClosed_tsupport _) hsub,hsub.trans (iUnion_subset (fun j => (hd j n).2.2.1))⟩
  · intro n x hx' hK
    exact Finset.sum_eq_zero (fun j _ => ((hd j n).2.2.2 x hx').1
      (fun hj => hK (mem_iUnion.mpr ⟨j,hj⟩)))
  · intro n x hx'
    have hb : ‖(V n x,gapBaseGradient S (V n) x)‖ ≤ ∑ j, C j := by
      rw [he n x hx']
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ((hd j n).2.2.2 x hx').2)
    simpa only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] using hb
  filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs),
    higher_lip_sum hs (fun j => (hη j).1) hsum,
    ae_all_iff.mpr (fun j => (h j).2.2.2)] with x hx' hs' ht
  simp only [fun n => he n x hx', hs']
  exact tendsto_finsetSum _ fun j _ => ht j

end RemovableSingularityLean.OneSidedCurvature
