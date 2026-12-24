/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.SlideDisks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The inner cut of a single end

§3. Intersect the rescaled end with the open unit cylinder and a
radial cutoff. The height bound separates the closure from the radial
cutoff, so every relative frontier point lies on the cylindrical side
and still belongs to the chosen end in the original coordinates.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set
open scoped RealInnerProductSpace

/-- Cut a relatively clopen end at cylindrical radius h. The rescaled
piece accumulates at the origin and has its relative frontier in the
original radial band. -/
theorem white_inner_cut {S : Set E3} {R h : ℝ} {n : E3} (hn : ‖n‖ = 1)
    (hh : 0 < h) (hhR : 2 * h < R)
    (hheight : ∀ z ∈ S, ‖z‖ ≤ 2 * h → |⟪z, n⟫| ≤ (1 / 2) * h)
    (V : Set (S ∩ ball (0 : E3) R : Set E3)) (ho : IsClopen V)
    (hz : (0 : E3) ∈ closure (Subtype.val '' V)) :
    let T := (fun z : E3 => h • z) ⁻¹' S
    ∃ U : Set T, IsOpen U ∧
      (∀ x ∈ U, ‖diskBase n x.val‖ < 1 ∧ |⟪n, x.val⟫| ≤ 1 / 2) ∧
      (0 : E3) ∈ closure (Subtype.val '' U) ∧
      ∀ x ∈ frontier U, ‖diskBase n x.val‖ = 1 ∧
        ‖h • x.val‖ ∈ Icc (h / 2) (2 * h) ∧ h • x.val ∈ Subtype.val '' V := by
  intro T
  let F : T → E3 := fun x => h • x.val
  let P : T → E3 := fun x => diskBase n x.val
  have hF : Continuous F := continuous_subtype_val.const_smul h
  have hP : Continuous P := (diskBase_continuous n).comp continuous_subtype_val
  have ht (x : T) (hx : ‖F x‖ ≤ 2 * h) : |⟪n, x.val⟫| ≤ 1 / 2 := by
    have hu := hheight (h • x.val) x.property hx
    rw [real_inner_smul_left, real_inner_comm, abs_mul, abs_of_pos hh,
      mul_comm (1 / 2), mul_le_mul_iff_right₀ hh] at hu
    exact hu
  obtain ⟨O, hO, he⟩ := isOpen_induced_iff.mp ho.isOpen
  let U := {x : T | ‖F x‖ < 2 * h ∧ ‖P x‖ < 1 ∧ F x ∈ O}
  have hu : IsOpen U := (isOpen_lt hF.norm continuous_const).inter
    ((isOpen_lt hP.norm continuous_const).inter (hO.preimage hF))
  refine ⟨U, hu, fun x hx => ⟨hx.2.1, ht x hx.1.le⟩, ?_, ?_⟩
  · have hi : Tendsto (fun z : E3 => h⁻¹ • z) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun z : E3 => h⁻¹ • z) := continuous_id.const_smul h⁻¹
      simpa only [smul_zero] using hc.tendsto 0
    have hb : ∀ᶠ z in 𝓝 (0 : E3), ‖diskBase n z‖ < 1 :=
      (diskBase_continuous n).norm.continuousAt.eventually_lt_const
        (by simp only [diskBase, inner_zero_right, zero_smul, sub_zero, norm_zero, zero_lt_one])
    refine mem_closure_iff_nhds.mpr fun A hA => ?_
    obtain ⟨_, ⟨⟨ha, hp⟩, hr⟩, y, hy, rfl⟩ := mem_closure_iff_nhds.mp hz _
      (inter_mem (hi (inter_mem hA hb)) (ball_mem_nhds _ (mul_pos zero_lt_two hh)))
    have hy' : h • h⁻¹ • y.val = y.val := smul_inv_smul₀ hh.ne' _
    let x : T := ⟨h⁻¹ • y.val, show h • h⁻¹ • y.val ∈ S by rw [hy']; exact y.property.1⟩
    refine ⟨x.val, ha, x, ?_, rfl⟩
    have hf : F x = y.val := hy'
    rw [← he] at hy
    exact ⟨hf.symm ▸ mem_ball_zero_iff.mp hr, hp, hf.symm ▸ (show y.val ∈ O from hy)⟩
  · have hcl : closure U ⊆ {x : T | ‖F x‖ ≤ 2 * h ∧ ‖P x‖ ≤ 1 ∧
        F x ∈ closure (Subtype.val '' V)} := by
      refine closure_minimal ?_ ((isClosed_le hF.norm continuous_const).inter
        ((isClosed_le hP.norm continuous_const).inter (isClosed_closure.preimage hF)))
      intro x hx
      let y : (S ∩ ball (0 : E3) R : Set E3) :=
        ⟨F x, x.property, mem_ball_zero_iff.mpr (hx.1.trans hhR)⟩
      refine ⟨hx.1.le, hx.2.1.le, subset_closure ⟨y, ?_, rfl⟩⟩
      rw [← he]
      exact hx.2.2
    intro x hx
    rw [hu.frontier_eq] at hx
    obtain ⟨hr, hp, hv⟩ := hcl hx.1
    let y : (S ∩ ball (0 : E3) R : Set E3) :=
      ⟨F x, x.property, mem_ball_zero_iff.mpr (hr.trans_lt hhR)⟩
    have hy : y ∈ V := ho.isClosed.closure_subset (closure_subtype.mpr hv)
    have hdiff : |‖x.val‖ - ‖P x‖| ≤ 1 / 2 := by
      apply (abs_norm_sub_norm_le x.val (P x)).trans
      unfold P diskBase
      rw [sub_sub_cancel, norm_smul, hn, mul_one, Real.norm_eq_abs]
      exact ht x hr
    have hnorm : ‖F x‖ = h * ‖x.val‖ := norm_smul_of_nonneg hh.le _
    have hr' : ‖F x‖ < 2 * h := by
      rw [hnorm, mul_comm 2]
      exact mul_lt_mul_of_pos_left (by linarith only [hp, (abs_le.mp hdiff).2]) hh
    have heq : ‖P x‖ = 1 := by
      rw [← he] at hy
      exact le_antisymm hp (le_of_not_gt fun h => hx.2 ⟨hr', h, hy⟩)
    refine ⟨heq, ⟨?_, hr⟩, ⟨y, hy, rfl⟩⟩
    change h / 2 ≤ ‖F x‖
    rw [hnorm, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith only [heq, (abs_le.mp hdiff).1]) hh.le

end RemovableSingularityLean.RemovalCriteria
