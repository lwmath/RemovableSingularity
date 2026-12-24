/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Variation
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

/-!
# Orientation towards the comparison sheet

§2. Work with the normal displacement on the base surface.
On the positive locus its length is the absolute height, and its direction
fixes one C¹ orientation even when no global normal has been chosen.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace Manifold

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {S T : Set Space} {p : Space} {F : Space → ℝ} {d : Space → Space}

/-- Pull the displacement back only along the chart. The ambient function
representing it need only be regular within the surface. -/
theorem exists_gap_orientation {X : Plane → Space} {s : Set Plane}
    (hF : defines_surface_at 2 F S p)
    (hd : ContDiffWithinAt ℝ 1 d S p) (hp' : d p ≠ 0)
    (hperp : ∀ᶠ y in 𝓝[S] p, ∀ v, fderiv ℝ F y v = 0 → ⟪d y, v⟫ = 0)
    (hT : ∀ᶠ y in 𝓝[S] p, y + d y ∈ T)
    (hs : IsOpen s) (h0 : 0 ∈ s) (hX0 : X 0 = p) (hX : ContDiffOn ℝ 2 X s)
    (hS : MapsTo X s S) :
    let n := fun x => NormedSpace.normalize (d (X x))
    let h := fun x => ‖d (X x)‖
    ∃ u : Set Plane, IsOpen u ∧ 0 ∈ u ∧ u ⊆ s ∧ ContDiffOn ℝ 1 n u ∧
      ContDiffOn ℝ 1 h u ∧ (∀ x ∈ u, 0 < h x) ∧ (∀ x ∈ u, ‖n x‖ = 1) ∧
      (∀ x ∈ u, ∀ v, ⟪n x, fderiv ℝ X x v⟫ = 0) ∧
      MapsTo (fun x => X x + h x • n x) u T := by
  intro n h
  have hs0 := hs.mem_nhds h0
  have hX' : ContDiffOn ℝ 1 X s := hX.of_le (by norm_num)
  have hc : Tendsto X (𝓝 0) (𝓝 p) := hX0 ▸ (hX.contDiffAt hs0).continuousAt
  have ht : Tendsto X (𝓝 0) (𝓝[S] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc, (hs.eventually_mem h0).mono fun _ hx => hS hx⟩
  have hcF : ContDiffAt ℝ 2 F p := contMDiffAt_iff_contDiffAt.mp hF.1
  have hd0 : ContDiffAt ℝ 1 (d ∘ X) 0 :=
    ((show ContDiffWithinAt ℝ 1 d S (X 0) by rw [hX0]; exact hd).comp 0
      (hX' _ h0) hS).contDiffAt hs0
  have hnz : (d ∘ X) 0 ≠ 0 := by simpa only [Function.comp_apply, hX0] using hp'
  have hne := hd0.continuousAt.eventually_ne hnz
  have hzero : F ∘ X =ᶠ[𝓝 0] Function.const Plane 0 := by
    filter_upwards [hs0, hc.eventually hF.2.2] with x hx hfx
    exact hfx.mp (hS hx)
  obtain ⟨u, hu, ho, h0u⟩ := mem_nhds_iff.mp
    (inter_mem hs0 (inter_mem (hd0.eventually (by simp)) (inter_mem hne
      (inter_mem (ht.eventually hperp) (inter_mem (ht.eventually hT)
        (inter_mem (hc.eventually (hcF.eventually (by simp))) hzero))))))
  have hd' : ContDiffOn ℝ 1 (d ∘ X) u := fun x hx => (hu hx).2.1.contDiffWithinAt
  have hne' (x) (hx : x ∈ u) : d (X x) ≠ 0 := (hu hx).2.2.1
  have hh : ContDiffOn ℝ 1 h u := hd'.norm ℝ hne'
  refine ⟨u, ho, h0u, fun _ hx => (hu hx).1,
    (hh.inv fun x hx => norm_ne_zero_iff.mpr (hne' x hx)).smul hd', hh,
    fun x hx => norm_pos_iff.mpr (hne' x hx),
    fun x hx => NormedSpace.norm_normalize (hne' x hx), ?_, ?_⟩
  · intro x hx v
    obtain ⟨hx', _, _, hv, _, hf, _⟩ := hu hx
    change ContDiffAt ℝ 2 F (X x) at hf
    change ∀ v, fderiv ℝ F (X x) v = 0 → ⟪d (X x), v⟫ = 0 at hv
    have he : F ∘ X =ᶠ[𝓝 x] Function.const Plane 0 :=
      (ho.eventually_mem hx).mono fun _ hy => (hu hy).2.2.2.2.2.2
    have H := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp x (hf.differentiableAt (by norm_num))
      ((hX'.contDiffAt (hs.mem_nhds hx')).differentiableAt one_ne_zero), fderiv_const] at H
    have ho' : ⟪d (X x), fderiv ℝ X x v⟫ = 0 := hv _ (DFunLike.congr_fun H v)
    rw [show n x = ‖d (X x)‖⁻¹ • d (X x) from rfl, real_inner_smul_left,
      ho', mul_zero]
  · intro x hx
    dsimp only [n, h]
    rw [NormedSpace.norm_smul_normalize]
    exact (hu hx).2.2.2.2.1

end RemovableSingularityLean.LocalGeometry
