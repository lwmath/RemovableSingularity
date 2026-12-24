/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVAtlas
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Cancellation of a local first-order defect across surface patches

§2. The partition sums to one on an ambient neighborhood
of the compact support. Its ambient gradients sum to zero there,
so every derivative term from differentiating the cutoffs cancels.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff

private theorem sv_gradient_sum_zero {ι : Type*} [Fintype ι] {w : ι → E3 → ℝ}
    (hw : ∀ i, ContDiff ℝ 1 (w i)) {y : E3}
    (hs : ∀ᶠ z in 𝓝 y, ∑ i, w i z = 1) : ∑ i, gradient (w i) y = 0 := by
  have he : (fun z => ∑ i, w i z) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := hs
  have hd : ∀ i ∈ Finset.univ, DifferentiableAt ℝ (w i) y :=
    fun i _ => (hw i).differentiable one_ne_zero _
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_sum hd, fderiv_const_apply] at h
  simp only [gradient, ← map_sum, h, map_zero]

/-- Patchwise testing against ambient smooth cutoffs gives the global
identity for compactly supported coefficients. -/
theorem sv_glue {k M : Set E3} {N : E3 → E3} {D : E3 → ℝ} {C : E3 → E3 →L[ℝ] ℝ}
    (hM : MeasurableSet M)
    (hcov : ∀ y ∈ M, ∃ p : SVPatch M N, y ∈ p.O)
    (hk : IsCompact k) (hkm : k ⊆ M)
    (hs : ∀ y ∈ M, y ∉ k → D y = 0 ∧ C y = 0)
    (hloc : ∀ p : SVPatch M N, ∀ w : E3 → ℝ, ContDiff ℝ 1 w → tsupport w ⊆ p.O →
      IntegrableOn (fun y => w y * D y + C y (gradient w y)) M (surfaceMeasure E3) ∧
        (∫ y in M, w y * D y + C y (gradient w y) ∂surfaceMeasure E3) = 0) :
    IntegrableOn D M (surfaceMeasure E3) ∧ (∫ y in M, D y ∂surfaceMeasure E3) = 0 := by
  classical
  let O := fun p : SVPatch M N => p.O
  obtain ⟨u, hu⟩ := hk.elim_finite_subcover O (fun p => p.ho)
    (fun y hy => mem_iUnion.mpr (hcov y (hkm hy)))
  have hku : k ⊆ ⋃ j : u, O j.val := by
    intro x hx
    obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp (hu hx)
    exact mem_iUnion.mpr ⟨⟨j, hj⟩, hjx⟩
  obtain ⟨V, hV, hkv, hsub, hc⟩ := exists_open_between_and_isCompact_closure hk
    (isOpen_iUnion (fun j : u => j.val.ho)) hku
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E3)
    hc.isClosed (fun j : u => O j.val) (fun j => j.val.ho) hsub
  let w : u → E3 → ℝ := fun j => ρ j
  have hw (j) : ContDiff ℝ 1 (w j) :=
    (contMDiff_iff_contDiff.mp (ρ j).contMDiff).of_le (by simp)
  let W := fun j y => w j y * D y + C y (gradient (w j) y)
  have hl (j : u) : IntegrableOn (W j) M (surfaceMeasure E3) ∧
      (∫ y in M, W j y ∂surfaceMeasure E3) = 0 :=
    hloc j.val (w j) (hw j) (hρ j)
  have heq : D =ᵐ[(surfaceMeasure E3).restrict M] fun y => ∑ j, W j y := by
    filter_upwards [ae_restrict_mem hM] with y hy
    by_cases h : y ∈ k
    · have hsum : ∀ᶠ z in 𝓝 y, ∑ j, w j z = 1 := by
        filter_upwards [hV.mem_nhds (hkv h)] with z hz
        rw [← finsum_eq_sum_of_fintype]
        exact ρ.sum_eq_one (subset_closure hz)
      unfold W
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum, hsum.self_of_nhds,
        sv_gradient_sum_zero hw hsum, map_zero, add_zero, one_mul]
    · obtain ⟨hd, hC⟩ := hs y hy h
      simp only [W, hd, hC, zero_apply, mul_zero, add_zero, Finset.sum_const_zero]
  have hi : ∀ j ∈ Finset.univ, Integrable (W j) ((surfaceMeasure E3).restrict M) :=
    fun j _ => (hl j).1
  refine ⟨(integrable_finsetSum _ hi).congr heq.symm, (integral_congr_ae heq).trans ?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_eq_zero fun j _ => (hl j).2

end RemovableSingularityLean.LocalGeometry
