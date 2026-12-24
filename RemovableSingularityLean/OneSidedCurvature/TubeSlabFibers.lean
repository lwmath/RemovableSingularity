/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.Foundations.Variation
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.NormNum

/-!
# Integrating the finite fiber bound on a slab

§4. Each Borel piece has a two-Lipschitz inverse on its planar
image. At a point in several images the inverse values are distinct
because the pieces are disjoint. Integrating their weighted count
therefore bounds the area of their union.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory
open scoped ENNReal NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "μ" => surfaceMeasure E3
local notation "ν" => surfaceMeasure Plane

private theorem tube_slab_piece {P : E3 → Plane} {s : Set E3} (hp : Continuous P)
    (hs : MeasurableSet s) (h : ∀ x ∈ s, ∀ z ∈ s, dist x z ≤ 2 * dist (P x) (P z)) :
    MeasurableSet (P '' s) ∧ μ s ≤ 4 * ν (P '' s) := by
  have hi : InjOn P s := by
    intro x hx z hz he
    have hu := h x hx z hz
    rw [he,dist_self,mul_zero] at hu
    exact dist_le_zero.mp hu
  refine ⟨hs.image_of_continuousOn_injOn hp.continuousOn hi,?_⟩
  have hl : LipschitzOnWith 2 (Function.invFunOn P s) (P '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩
    rw [hi.leftInvOn_invFunOn hx,hi.leftInvOn_invFunOn hz,NNReal.coe_two]
    exact h x hx z hz
  have hb := hl.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2)
  rw [hi.invFunOn_image (Subset.refl s),ENNReal.rpow_two,ENNReal.coe_two] at hb
  norm_num at hb
  simp only [surfaceMeasure,smul_apply,smul_eq_mul]
  rw [mul_left_comm 4]
  exact mul_le_mul_right hb _

theorem tube_slab_fibers {P : E3 → Plane} {S : Set E3} {D : Set Plane} {b W : ℝ≥0∞}
    (hp : Continuous P) (hD : MeasurableSet D) (hm : MapsTo P S D)
    (hcount : ∀ y ∈ D, ∀ B : Finset E3, (↑B : Set E3) ⊆ {x ∈ S | P x = y} →
      B.card * b ≤ W)
    {n : ℕ} {K : Fin n → Set E3}
    (hk : ∀ i, MeasurableSet (K i) ∧ K i ⊆ S ∧
      ∀ x ∈ K i, ∀ z ∈ K i, dist x z ≤ 2 * dist (P x) (P z))
    (hd : Pairwise (fun i j => Disjoint (K i) (K j))) :
    μ (⋃ i, K i) * b ≤ 4 * (W * ν D) := by
  classical
  let V := fun i => P '' K i
  let u := fun i => (V i).indicator (fun _ => b)
  have hpiece (i) := tube_slab_piece hp (hk i).1 (hk i).2.2
  have hmV (i) : MeasurableSet (V i) := (hpiece i).1
  have hV (i) : V i ⊆ D := image_subset_iff.mpr ((hk i).2.1.trans hm)
  have hu (i) : Measurable (u i) := measurable_const.indicator (hmV i)
  have hpoint (y) (hy : y ∈ D) : (∑ i, u i y) ≤ W := by
    let I := Finset.univ.filter fun i => y ∈ V i
    let F := fun i => Function.invFunOn P (K i) y
    have hf (i) (hi : i ∈ I) : F i ∈ K i ∧ P (F i) = y :=
      Function.invFunOn_pos (Finset.mem_filter.mp hi).2
    have hi : InjOn F (↑I : Set (Fin n)) := by
      intro i hi j hj he
      by_contra hne
      exact disjoint_left.mp (hd hne) (hf i hi).1 (he.symm ▸ (hf j hj).1)
    have hsub : (↑(I.image F) : Set E3) ⊆ {x ∈ S | P x = y} := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(hk i).2.1 (hf i hi).1,(hf i hi).2⟩
    have h := hcount y hy _ hsub
    rw [Finset.card_image_of_injOn hi] at h
    simp only [u,indicator,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact h
  have hsum : (∑ i, ν (V i) * b) ≤ W * ν D := by
    calc
      _ = ∑ i, ∫⁻ y in D, u i y ∂ν := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold u
        rw [lintegral_indicator_const (hmV i),Measure.restrict_apply (hmV i),
          inter_eq_left.mpr (hV i),mul_comm]
      _ = ∫⁻ y in D, ∑ i, u i y ∂ν := (lintegral_finsetSum _ (fun i _ => hu i)).symm
      _ ≤ ∫⁻ _ in D, W ∂ν := setLIntegral_mono' hD hpoint
      _ = _ := setLIntegral_const _ _
  have harea : μ (⋃ i, K i) ≤ ∑ i, 4 * ν (V i) := by
    refine (measure_iUnion_le K).trans ?_
    rw [tsum_fintype]
    exact Finset.sum_le_sum fun i _ => (hpiece i).2
  rw [← Finset.mul_sum] at harea
  refine (mul_le_mul_left harea b).trans ?_
  rw [mul_assoc,Finset.sum_mul]
  exact mul_le_mul_right hsum _

end RemovableSingularityLean.OneSidedCurvature
