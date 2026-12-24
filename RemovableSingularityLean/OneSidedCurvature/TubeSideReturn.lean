/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallInterior
public import RemovableSingularityLean.RemovalCriteria.WhiteDilation
import RemovableSingularityLean.OneSidedCurvature.MassRadiusInter

/-!
# Returning a graph to its physical scale

§4 and §6. Relative openness transfers by the inverse
dilation. The curvature estimate holds for the full surface, even
though the normalized estimate concerns the positive part only.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry RemovalCriteria

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_side_return {T V : Set E3} {c q e : E3} {ρ d C : ℝ} {i : Plane →ₗᵢ[ℝ] E3}
    {v : Plane → ℝ} (hT : embedded_surface T) (hv : IsOpen V) (hρ : 0 < ρ) :
    let A := fun y : E3 => c + ρ • y
    let S := (A ⁻¹' T) ∩ V
    let g := fun y => q + d • (i y + v y • e)
    tubeWallUnit S q e d i v →
    (∀ y ∈ ball 0 (1 / 2), gapBaseCurvature S (g y) ≤ C) →
    tubeWallUnit T (A q) e (ρ * d) i v ∧
    ∀ y ∈ ball 0 (1 / 2), gapBaseCurvature T (A (g y)) ≤ C / ρ := by
  intro A S g hunit hcurv
  have heq : (fun y => A q + (ρ * d) • (i y + v y • e)) = A ∘ g := by
    funext y
    simp only [Function.comp_apply,A,g,smul_add,mul_smul,add_assoc]
  constructor
  · refine ⟨hunit.1,hunit.2.1,?_⟩
    rw [heq]
    intro y hy
    obtain ⟨hgy,hg⟩ := hunit.2.2 y hy
    refine ⟨hgy.1,?_⟩
    let B := fun z : E3 => ρ⁻¹ • (z - c)
    have hb (z) : A (B z) = z := by simp only [A,B,smul_inv_smul₀ hρ.ne',add_sub_cancel]
    have hb' (z) : B (A z) = z := by simp only [A,B,add_sub_cancel_left,inv_smul_smul₀ hρ.ne']
    have hc : Continuous B := by unfold B; fun_prop
    have hl : Tendsto B (𝓝[T] (A (g y))) (𝓝[S] (g y)) := by
      have ht : Tendsto B (𝓝[T] (A (g y))) (𝓝 (g y)) := by
        simpa only [hb'] using (hc.continuousWithinAt (s := T) (x := A (g y))).tendsto
      refine tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩
      filter_upwards [self_mem_nhdsWithin,ht.eventually (hv.mem_nhds hgy.2)] with z hz hz'
      exact ⟨show A (B z) ∈ T by rwa [hb],hz'⟩
    filter_upwards [hl.eventually hg] with z hz
    obtain ⟨w,hw,he⟩ := hz
    exact ⟨w,hw,(congrArg A he).trans (hb z)⟩
  · intro y hy
    have hy' := (hunit.2.2 y (ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) hy)).1
    have h := hcurv y hy
    rw [mass_curvature_inter (embedded_surface_dilation hρ hT) hv hy',
      gapBaseCurvature_dilation hρ hT hy'.1] at h
    exact (le_div_iff₀' hρ).mpr h

end RemovableSingularityLean.OneSidedCurvature
