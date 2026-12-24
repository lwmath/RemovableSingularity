/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.RoundSeam
public import RemovableSingularityLean.FiniteGenus.RegularBoundary
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Regularity of a sublevel and its conormal

§3. For a C¹ sublevel surface, a nonzero projected
gradient gives regular edge charts and the actual continuous
outer unit conormal, independent of the defining equation of S.
-/

public section

open Set Metric Filter Topology NormedSpace InnerProductSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

variable {S : Set E3} {g f : E3 → ℝ} {x : E3}

local notation "D" => (Set.ofPred fun y : E3 => y ∈ S ∧ g y ≤ 0)
local notation "Y" => (Set.ofPred fun y : E3 => y ∈ S ∧ g y = 0)

/-- The normalized tangent projection of the gradient of a defining
inequality g ≤ 0. -/
@[expose] noncomputable def outerNormal (hs : embedded_surface S) (g : E3 → ℝ) (x : E3) : E3 :=
  normalize (surfaceProjection hs x (gradient g x))

theorem outerNormal_continuousWithinAt (hs : embedded_surface S)
    (hx : x ∈ S) (hg : ContDiffAt ℝ 1 g x)
    (hn : surfaceProjection hs x (gradient g x) ≠ 0) :
    ContinuousWithinAt (outerNormal hs g) S x := by
  obtain ⟨ν, hc, he⟩ := local_projection_normal hs hx
  have hv : ContinuousAt (gradient g) x :=
    (toDual ℝ E3).symm.continuous.continuousAt.comp (hg.continuousAt_fderiv one_ne_zero)
  let F := fun y => surfaceProjection hs y (gradient g y)
  have hF : ContinuousWithinAt F S x := by
    have hh := hv.sub ((hv.inner (𝕜 := ℝ) hc.continuousAt).smul hc.continuousAt)
    refine hh.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds he, self_mem_nhdsWithin] with y hy hy'
    exact (hy hy').2.1 _
  exact (hF.norm.inv₀ (norm_ne_zero_iff.mpr hn)).smul hF

theorem outerNormal_outward (hs : embedded_surface S) (hx : x ∈ S)
    (hf : defines_surface_at 2 f S x) (hn : surfaceProjection hs x (gradient g x) ≠ 0) :
    let n := outerNormal hs g x
    ‖n‖ = 1 ∧ fderiv ℝ f x n = 0 ∧ 0 < fderiv ℝ g x n ∧
      ∀ v, fderiv ℝ f x v = 0 → fderiv ℝ g x v = 0 → ⟪n, v⟫ = 0 := by
  intro n
  let v := surfaceProjection hs x (gradient g x)
  have ht : fderiv ℝ f x v = 0 := by
    unfold v
    rw [surfaceProjection_of_equation hs hx hf]
    exact (fderiv ℝ f x).ker.starProjection_apply_mem _
  have he (w : E3) (hw : fderiv ℝ f x w = 0) : fderiv ℝ g x w = ⟪v, w⟫ := by
    unfold v
    rw [surfaceProjection_of_equation hs hx hf, ← inner_gradient_left]
    exact sub_eq_zero.mp (by
      rw [← inner_sub_left]
      exact Submodule.starProjection_inner_eq_zero (K := (fderiv ℝ f x).ker) _ _ hw)
  have he' : n = ‖v‖⁻¹ • v := rfl
  refine ⟨norm_normalize hn, ?_, ?_, ?_⟩
  · rw [he', map_smul, ht, smul_zero]
  · rw [he', map_smul, smul_eq_mul, he v ht, real_inner_self_eq_norm_sq]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn)) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))
  · intro w hw hw'
    rw [he', real_inner_smul_left, ← he w hw, hw', mul_zero]

theorem compact_sublevel_edge (hc : IsCompact D) (hg : ∀ x ∈ D, ContDiffAt ℝ 1 g x) :
    IsCompact Y := by
  have hh : ContinuousOn g D := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have he : Y = D ∩ g ⁻¹' ({0} : Set ℝ) :=
    Set.ext fun _ => ⟨fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [he]
  exact hc.of_isClosed_subset (hh.preimage_isClosed_of_isClosed hc.isClosed isClosed_singleton)
    inter_subset_left

private theorem regular_sublevel_data (hs : embedded_surface S)
    (hg : ∀ x ∈ D, ContDiffAt ℝ 1 g x)
    (hn : ∀ x ∈ Y, surfaceProjection hs x (gradient g x) ≠ 0)
    (hx : x ∈ D) :
    ∃ (f : E3 → ℝ) (L M : E3 →L[ℝ] ℝ),
      HasStrictFDerivAt f L x ∧ L ≠ 0 ∧ (∀ᶠ y in 𝓝 x, y ∈ S ↔ f y = 0) ∧
        HasStrictFDerivAt (-g) M x ∧ ((-g) x = 0 → Function.Surjective (L.prod M)) := by
  obtain ⟨f, hf⟩ := hs _ hx.1
  obtain ⟨hd, hne⟩ := strict_surface_equation hf
  have hc := (hg _ hx).hasStrictFDerivAt ((hg _ hx).differentiableAt one_ne_zero).hasFDerivAt
    one_ne_zero
  refine ⟨f, _, _, hd, hne, hf.2.2, hc.neg, fun he => ?_⟩
  have h := outerNormal_outward hs hx.1 hf (hn _ ⟨hx.1, neg_eq_zero.mp he⟩)
  exact transverse_coordinates hne h.2.1 (neg_ne_zero.mpr h.2.2.1.ne')

/-- Topological charts for the actual rounded domain and its edge. -/
theorem charted_sublevel_and_edge (hs : embedded_surface S)
    (hg : ∀ x ∈ D, ContDiffAt ℝ 1 g x)
    (hn : ∀ x ∈ Y, surfaceProjection hs x (gradient g x) ≠ 0) :
    Nonempty (ChartedSpace (EuclideanHalfSpace 2) D) ∧ Nonempty (ChartedSpace ℝ Y) := by
  constructor
  · apply charted_regular_double_cut (S := S) (g := -g) (h := fun _ => 1)
      finrank_euclideanSpace_fin
    · ext x
      simp
    intro x hx
    obtain ⟨f, L, M, hf, hL, he, hm, ht⟩ := regular_sublevel_data hs hg hn hx
    exact ⟨f, L, M, 0, hf, hL, he, hm, hasStrictFDerivAt_const _ _, ht,
      fun h => (one_ne_zero h).elim, fun _ h => (one_ne_zero h).elim⟩
  · apply charted_cut_outline (S := S) (g := -g) (h := fun _ => 1) finrank_euclideanSpace_fin
    · ext x
      simp
    intro x hx
    obtain ⟨f, L, M, hf, _, he, hm, ht⟩ := regular_sublevel_data hs hg hn
      (show x ∈ D from ⟨hx.1, hx.2.le⟩)
    exact ⟨f, L, M, 0, hf, he, hm, hasStrictFDerivAt_const _ _, ht,
      fun h => (one_ne_zero h).elim, fun _ h => (one_ne_zero h).elim⟩

end RemovableSingularityLean.FiniteGenus
