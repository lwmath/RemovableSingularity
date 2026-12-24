/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.Foundations.GenusTransport

/-!
# Finite genus in normalized coordinates

§1 and §2. The rescaled surface is the preimage by
`y ↦ x₀ + t • y` of the chart image of the portion in the chart source.
The same integer bounds all sufficiently small scales. This is the
closed ball formulation needed for compact level sets in §3.
-/

public section

open Set Metric
open scoped Topology

namespace RemovableSingularityLean

variable {N E : Type*} [TopologicalSpace N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S U W : Set N} {p : N} {g₀ : ℕ} {t : ℝ}

/-- The exact genus bound is invariant under the coordinate map followed
by translation and rescaling. -/
theorem genus_sum_le_chartScale_iff (e : OpenPartialHomeomorph N E) (x₀ : E) (ht : 0 < t) :
    genus_sum_le ((fun y : E => x₀ + t • y) ⁻¹' (e '' (S ∩ e.source))) g₀ ↔
      genus_sum_le (S ∩ e.source) g₀ := by
  let a : E ≃ₜ E := (Homeomorph.smulOfNeZero t ht.ne').trans (Homeomorph.addLeft x₀)
  have he := genus_sum_le_iff_homeomorph (g₀ := g₀) (a.symm.image (e '' (S ∩ e.source)))
  rw [a.symm.image_eq_preimage_symm, Homeomorph.symm_symm] at he
  exact he.symm.trans (genus_sum_le_image_iff e inter_subset_right)

theorem finite_genus_chartScale_iff (e : OpenPartialHomeomorph N E) (x₀ : E) (ht : 0 < t) :
    finite_genus ((fun y : E => x₀ + t • y) ⁻¹' (e '' (S ∩ e.source))) ↔
      finite_genus (S ∩ e.source) :=
  exists_congr fun _ => genus_sum_le_chartScale_iff e x₀ ht

/-- A bound on a surface in a window transfers directly to the
intersection of the rescaled surface and rescaled window. -/
theorem genus_sum_le.chartScale (h : genus_sum_le (S ∩ W) g₀)
    (e : OpenPartialHomeomorph N E) (x₀ : E) (ht : 0 < t) :
    let a := fun y : E => x₀ + t • y
    genus_sum_le ((a ⁻¹' (e '' (S ∩ e.source))) ∩ (a ⁻¹' (e '' (e.source ∩ W)))) g₀ := by
  intro a
  refine ((genus_sum_le_chartScale_iff (S := S ∩ W) e x₀ ht).mpr
    (h.mono inter_subset_left)).mono ?_
  rintro y ⟨⟨z, ⟨hz, hz'⟩, he⟩, ⟨w, ⟨hw, hw'⟩, he'⟩⟩
  have heq : z = w := e.injOn hz' hw (he.trans he'.symm)
  exact ⟨z, ⟨⟨hz, heq.symm ▸ hw'⟩, hz'⟩, he⟩

/-- The witness for a punctured neighborhood applies simultaneously
to all sufficiently small closed unit balls in this chart. -/
theorem genus_sum_le.chartScale_closedBall (h : genus_sum_le (S ∩ (W \ {p})) g₀)
    (hp : p ∉ S) (hW : W ∈ 𝓝 p) (e : OpenPartialHomeomorph N E) (he : p ∈ e.source) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, 0 < t → t ≤ R →
      genus_sum_le (((fun y : E => e p + t • y) ⁻¹' (e '' (S ∩ e.source))) ∩
        closedBall 0 1) g₀ := by
  have h' : genus_sum_le (S ∩ W) g₀ := by
    refine h.mono ?_
    rintro z ⟨hz, hw⟩
    exact ⟨hz, hw, fun hzp => hp ((show z = p from hzp) ▸ hz)⟩
  have hn := e.image_mem_nhds he (Filter.inter_mem (e.open_source.mem_nhds he) hW)
  obtain ⟨R, hR, hsub⟩ := nhds_basis_closedBall.mem_iff.mp hn
  refine ⟨R, hR, fun t ht htR => (h'.chartScale e (e p) ht).mono ?_⟩
  rintro y ⟨hy, hy'⟩
  refine ⟨hy, hsub ?_⟩
  rw [mem_closedBall, dist_zero_right] at hy'
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
  exact (mul_le_of_le_one_right ht.le hy').trans htR

/-- The finite-genus assumption of the introduction gives a single
integer for every coordinate chart at the puncture. Only the radius
can depend on the chart. -/
theorem exists_genus_sum_le_chartScale (hS : S ⊆ U \ {p})
    (hloc : ∃ W : Set N, IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ finite_genus (S ∩ (W \ {p}))) :
    ∃ g₀ : ℕ, ∀ e : OpenPartialHomeomorph N E, p ∈ e.source →
      ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, 0 < t → t ≤ R →
        genus_sum_le (((fun y : E => e p + t • y) ⁻¹' (e '' (S ∩ e.source))) ∩
          closedBall 0 1) g₀ := by
  obtain ⟨W, hW, hp, _, g₀, hg⟩ := hloc
  exact ⟨g₀, hg.chartScale_closedBall (fun h => (hS h).2 rfl) (hW.mem_nhds hp)⟩

end RemovableSingularityLean

end
