/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherTestDensity
public import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Gluing the logarithmic test on the support of an ambient cutoff

§4. Use a partition summing to one on a neighborhood of the
support relative to the surface. The projected derivative commutes
with this finite sum, including at the boundary of the support.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology LocalGeometry MeasureTheory
open scoped RealInnerProductSpace ContDiff Manifold

variable {S : Set E3} {V f : E3 → ℝ} {L Y : E3 → E3} {η : ℝ} {ψ : E3 → ℝ}

private theorem higher_test_sum {ι : Type*} [Fintype ι] {φ : ι → E3 → ℝ}
    (hs : embedded_surface S) {x : E3} (hx : x ∈ S)
    (hψ : ContDiff ℝ 1 ψ) (hc : ∀ i, ContDiff ℝ 1 (φ i))
    (he : ψ =ᶠ[𝓝 x] fun z => ∑ i, φ i z) :
    higherTestDensity S V f L Y η ψ x = ∑ i, higherTestDensity S V f L Y η (φ i) x := by
  obtain ⟨g,hg⟩ := hs x hx
  have hd : ∀ i ∈ Finset.univ, DifferentiableAt ℝ (φ i) x :=
    fun i _ => (hc i).differentiable one_ne_zero _
  have h : gradient ψ x = ∑ i, gradient (φ i) x := by
    simp only [gradient, he.fderiv_eq, fderiv_fun_sum hd, map_sum]
  have hG : gapBaseGradient S ψ x = ∑ i, gapBaseGradient S (φ i) x := by
    rw [higher_gradient_local hs hx hg (hψ.differentiable one_ne_zero _), h]
    simp only [higher_gradient_local hs hx hg ((hc _).differentiable one_ne_zero _),
      Finset.sum_sub_distrib, inner_sum, Finset.sum_smul]
  simp only [higherTestDensity, hG, he.self_of_nhds, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_smul, ← Finset.sum_add_distrib, inner_sum]

theorem higher_glue_test (hs : embedded_surface S) (hψ : ContDiff ℝ 1 ψ)
    (hk : IsCompact (S ∩ tsupport ψ))
    (hloc : ∀ x ∈ S ∩ tsupport ψ, ∃ O : Set E3, IsOpen O ∧ x ∈ O ∧
      ∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ O →
        IntegrableOn (higherTestDensity S V f L Y η φ) S (surfaceMeasure E3) ∧
        (∫ z in S, higherTestDensity S V f L Y η φ z ∂surfaceMeasure E3) = 0) :
    IntegrableOn (higherTestDensity S V f L Y η ψ) S (surfaceMeasure E3) ∧
      (∫ z in S, higherTestDensity S V f L Y η ψ z ∂surfaceMeasure E3) = 0 := by
  classical
  let K := S ∩ tsupport ψ
  choose O ho hx hp using fun x : K => hloc x x.property
  obtain ⟨u,hu⟩ := hk.elim_finite_subcover O ho
    (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩, hx ⟨x,h⟩⟩)
  have hku : K ⊆ ⋃ j : u, O j.val := by
    intro x h
    obtain ⟨j,hj,hjx⟩ := mem_iUnion₂.mp (hu h)
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,hjx⟩
  obtain ⟨W,hW,hkw,hsub,hc⟩ := exists_open_between_and_isCompact_closure hk
    (isOpen_iUnion (fun j : u => ho j.val)) hku
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E3)
    hc.isClosed (fun j : u => O j.val) (fun j => ho j.val) hsub
  let φ : u → E3 → ℝ := fun j => (ρ j : E3 → ℝ) * ψ
  have hφ (j) : ContDiff ℝ 1 (φ j) :=
    ((contMDiff_iff_contDiff.mp (ρ j).contMDiff).of_le (by simp)).mul hψ
  let D := fun j => higherTestDensity S V f L Y η (φ j)
  have hD (j : u) : IntegrableOn (D j) S (surfaceMeasure E3) ∧
      (∫ z in S, D j z ∂surfaceMeasure E3) = 0 :=
    hp j.val _ (hφ j) (tsupport_mul_subset_left.trans (hρ j))
  have he : higherTestDensity S V f L Y η ψ =ᵐ[(surfaceMeasure E3).restrict S]
      fun z => ∑ j, D j z := by
    filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs)] with x h
    apply higher_test_sum hs h hψ hφ
    by_cases hz : x ∈ tsupport ψ
    · filter_upwards [hW.mem_nhds (hkw ⟨h,hz⟩)] with z hz'
      simp only [φ, Pi.mul_apply, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype,
        ρ.sum_eq_one (subset_closure hz'), one_mul]
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with z hz'
      simp [φ, hz']
  have hi : ∀ j ∈ Finset.univ, Integrable (D j) ((surfaceMeasure E3).restrict S) :=
    fun j _ => (hD j).1
  refine ⟨(integrable_finsetSum _ hi).congr he.symm, (integral_congr_ae he).trans ?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_eq_zero fun j _ => (hD j).2

end RemovableSingularityLean.OneSidedCurvature
