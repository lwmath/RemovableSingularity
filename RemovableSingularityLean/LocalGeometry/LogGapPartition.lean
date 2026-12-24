/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapVariation
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Localizing the first variation in a base chart

§2. A finite smooth partition on the relative support suffices. The
identity of the test jets uses the derivative of the sum on the open set,
including at the boundary of the support.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : E → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  {R : ∀ x, (E →L[ℝ] ℝ) →ₗ[ℝ] T x} {L : ∀ x, ℝ × T x → ℝ}
  {w : ∀ x, ℝ × T x} {ψ : E → ℝ} {s : Set E}
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

private theorem gapEulerIntegrand_of_sum {ι : Type*} [Fintype ι] {η : ι → E → ℝ}
    (hs : IsOpen s) (hsum : ∀ x ∈ s, ψ x = ∑ i, η i x)
    (hd : ∀ i, ContDiffOn ℝ 1 (η i) s)
    (he : ∀ i, IntegrableOn (gapEulerIntegrand R L w (η i)) s μ ∧
      (∫ x in s, gapEulerIntegrand R L w (η i) x ∂μ) = 0) :
    IntegrableOn (gapEulerIntegrand R L w ψ) s μ ∧
    (∫ x in s, gapEulerIntegrand R L w ψ x ∂μ) = 0 := by
  let F := fun i => gapEulerIntegrand R L w (η i)
  have heq : gapEulerIntegrand R L w ψ =ᵐ[μ.restrict s] (fun x => ∑ i, F i x) := by
    filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
    have hg : ψ =ᶠ[𝓝 x] fun y => ∑ i, η i y :=
      (hs.eventually_mem hx).mono fun y hy => hsum y hy
    have hjet : gapTestJet R ψ x = ∑ i, gapTestJet R (η i) x := by
      have hd' : ∀ i ∈ Finset.univ, DifferentiableAt ℝ (η i) x :=
        fun i _ => ((hd i).contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
      ext <;> simp only [gapTestJet, Prod.fst_sum, Prod.snd_sum, hsum x hx, hg.fderiv_eq,
        fderiv_fun_sum hd', map_sum]
    rw [gapEulerIntegrand, hjet, map_sum]
    rfl
  have hi : ∀ i ∈ Finset.univ, Integrable (F i) (μ.restrict s) := fun i _ => (he i).1
  refine ⟨(integrable_finsetSum _ hi).congr heq.symm, (integral_congr_ae heq).trans ?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_eq_zero fun i _ => (he i).2

/-- It suffices to realize variations supported in single members of an
arbitrary open cover. The test only has to be C¹ in the open base chart. -/
theorem gapEulerIntegrand_of_local [FiniteDimensional ℝ E] {ι : Type*} {U : ι → Set E}
    (hs : IsOpen s) (ho : ∀ i, IsOpen (U i)) (hcov : s ⊆ ⋃ i, U i)
    (he : ∀ i, ∀ η : E → ℝ, HasCompactSupport (s.domRestrict η) → ContDiffOn ℝ 1 η s →
      tsupport η ⊆ U i → IntegrableOn (gapEulerIntegrand R L w η) s μ ∧
        (∫ x in s, gapEulerIntegrand R L w η x ∂μ) = 0)
    (ψ : E → ℝ) (hc : HasCompactSupport (s.domRestrict ψ)) (hd : ContDiffOn ℝ 1 ψ s) :
    IntegrableOn (gapEulerIntegrand R L w ψ) s μ ∧
    (∫ x in s, gapEulerIntegrand R L w ψ x ∂μ) = 0 := by
  classical
  obtain ⟨k, hk, hks, hz⟩ := gapTestJet_support hs hc R
  obtain ⟨u, hu⟩ := hk.elim_finite_subcover U ho (hks.trans hcov)
  have hku : k ⊆ ⋃ i : u, U i.val := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hu hx)
    obtain ⟨h, hx'⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, h⟩, hx'⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E)
    hk.isClosed (fun i : u => U i.val) (fun i => ho i.val) hku
  let η (i : u) (x : E) := ρ i x * ψ x
  have hdη (i : u) : ContDiffOn ℝ 1 (η i) s :=
    ((contMDiff_iff_contDiff.mp (ρ i).contMDiff).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn.mul hd
  refine gapEulerIntegrand_of_sum (η := η) hs ?_ hdη ?_
  · intro x hx
    simp only [η, ← Finset.sum_mul]
    by_cases h : x ∈ k
    · rw [← finsum_eq_sum_of_fintype, ρ.sum_eq_one h, one_mul]
    · have hψ : ψ x = 0 := congrArg Prod.fst (hz x ⟨hx, h⟩)
      rw [hψ, mul_zero]
  · intro i
    exact he i.val (η i) (hc.mul_left (f := s.domRestrict (ρ i))) (hdη i)
      (tsupport_mul_subset_left.trans (hρ i))

end RemovableSingularityLean.LocalGeometry
