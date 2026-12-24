/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSideRestrict
public import RemovableSingularityLean.RemovalCriteria.WhiteDilation

/-!
# Restricting the physical surface to a rescaled tube

§4 and §6. Pull the full surface back by the positive
dilation, then restrict its variations to the open tube. No
normal is chosen on the original surface.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set RemovalCriteria LocalGeometry

theorem tube_side_dilation {F : E3 → E3 → ℝ} {T Ω U : Set E3} {c : E3} {ρ : ℝ}
    (hT : embedded_surface T) (hp : proper_in T Ω)
    (hstat : stationary F T Ω) (hstable : stable F T Ω) (hρ : 0 < ρ) (ho : IsOpen U) :
    let A := fun y : E3 => c + ρ • y
    let S := (A ⁻¹' T) ∩ U
    let G := fun y n => F (A y) n
    A '' U ⊆ Ω → embedded_surface S ∧ proper_in S U ∧ stationary G S U ∧ stable G S U := by
  intro A S G hU
  have ha : Function.Surjective A := by
    intro x
    exact ⟨ρ⁻¹ • (x - c), by simp only [A,smul_inv_smul₀ hρ.ne',add_sub_cancel]⟩
  have hu : U ⊆ A ⁻¹' Ω := fun _ hx => hU (mem_image_of_mem A hx)
  have hc : Continuous A := by
    unfold A
    fun_prop
  have hpr : proper_in (A ⁻¹' T) (A ⁻¹' Ω) := by
    refine ⟨preimage_mono hp.1,fun x hx => hp.2 ⟨?_,hx.2⟩⟩
    exact (closure_minimal (preimage_mono subset_closure)
      (isClosed_closure.preimage hc)) hx.1
  have hst : stationary G (A ⁻¹' T) (A ⁻¹' Ω) := by
    apply stationary_chart_dilation (G := F) (x₀ := c) hρ
    rw [Set.image_preimage_eq _ ha,Set.image_preimage_eq _ ha]
    exact hstat
  have hsb : stable G (A ⁻¹' T) (A ⁻¹' Ω) := by
    apply stable_chart_dilation (G := F) (x₀ := c) hρ
    rw [Set.image_preimage_eq _ ha,Set.image_preimage_eq _ ha]
    exact hstable
  have hproper : proper_in S U := hpr.inter hu
  exact ⟨(embedded_surface_dilation hρ hT).inter_open ho,hproper,
    tube_slab_restrict_test hproper ho hu inter_subset_right rfl hst,
    tube_slab_restrict_test hproper ho hu inter_subset_right rfl hsb⟩

end RemovableSingularityLean.OneSidedCurvature
