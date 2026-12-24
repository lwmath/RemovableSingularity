/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Extension
public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import RemovableSingularityLean.RemovalCriteria.WhiteDilation
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Tactic.NormNum

/-!
# Returning from the rescaled chart

A regular defining equation at the filled center of the unit ball pulls back
to one at the puncture. Properness identifies the resulting surface with
the relative closure in the original ambient set.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Set Metric Filter Topology
open scoped ContDiff Manifold

local notation "I₃" => 𝓘(ℝ, E3)

/-- Embeddedness after filling the rescaled chart implies embeddedness across the puncture. -/
theorem white_chart_insert {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
    {S Ω : Set N} {p : N} {e : OpenPartialHomeomorph N E3} {t : ℝ}
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (hep : p ∈ e.source) (ht : 0 < t)
    (hΩ : p ∈ Ω) (hs : embedded_surface S) (hp : proper_in S (Ω \ {p}))
    (ha : p ∈ closure S)
    (hM : embedded_surface (insert 0 (((fun y : E3 => e p + t • y) ⁻¹' (e '' (S ∩ e.source))) ∩
      ball (0 : E3) 1))) :
    embedded_surface (closure S ∩ Ω) := by
  rw [closure_inter_eq_insert hp hΩ ha, hs.insert_iff]
  let a := fun y : E3 => e p + t • y
  let b := fun y : E3 => -(t⁻¹ • e p) + t⁻¹ • y
  have hbp : b (e p) = 0 := neg_add_cancel _
  have hab (y : E3) : a (b y) = y := by
    unfold a b
    rw [smul_add, smul_neg, smul_inv_smul₀ ht.ne', smul_inv_smul₀ ht.ne',
      ← add_assoc, add_neg_cancel, zero_add]
  let M := (a ⁻¹' (e '' (S ∩ e.source))) ∩ ball (0 : E3) 1
  have hb : embedded_surface (b ⁻¹' insert 0 M) :=
    embedded_surface_dilation (p := -(t⁻¹ • e p)) (inv_pos.mpr ht) hM
  obtain ⟨f, hf⟩ := hb (e p) (Or.inl hbp)
  have hc := contMDiffAt_of_mem_maximalAtlas he hep
  have hd : e.MDifferentiable I₃ I₃ :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  refine ⟨f ∘ e, hf.1.comp p (hc.of_le (by simp)), ?_, ?_⟩
  · intro h
    apply hf.2.1
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := hd.mfderiv_surjective hep w
    rw [← mfderiv_comp_apply p (hf.1.mdifferentiableAt (by norm_num))
      (hd.mdifferentiableAt hep) v, h]
    rfl
  · have hb₀ : b (e p) ∈ ball (0 : E3) 1 := by rw [hbp]; exact mem_ball_self one_pos
    have hb' : Continuous b := by unfold b; fun_prop
    filter_upwards [e.open_source.mem_nhds hep, hc.continuousAt.eventually hf.2.2,
      (hb'.continuousAt.comp hc.continuousAt).eventually (isOpen_ball.mem_nhds hb₀)]
      with y hy hf' hby
    change y ∈ insert p S ↔ f (e y) = 0
    rw [← hf']
    change y ∈ insert p S ↔ b (e y) = 0 ∨
      a (b (e y)) ∈ e '' (S ∩ e.source) ∧ b (e y) ∈ ball (0 : E3) 1
    rw [hab]
    constructor
    · rintro (rfl | h)
      · exact Or.inl hbp
      · exact Or.inr ⟨⟨y, ⟨h, hy⟩, rfl⟩, hby⟩
    · rintro (h | ⟨⟨z, hz, hzy⟩, _⟩)
      · have h' := hab (e y)
        rw [h] at h'
        exact Or.inl (e.injOn hy hep (h'.symm.trans (by simp [a])))
      · exact Or.inr ((e.injOn hz.2 hy hzy) ▸ hz.1)

end RemovableSingularityLean.RemovalCriteria
