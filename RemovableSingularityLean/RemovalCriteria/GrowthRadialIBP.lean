/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthRadialChart
public import RemovableSingularityLean.RemovalCriteria.GrowthRadialIntegral
import RemovableSingularityLean.LocalGeometry.SVSmooth
import RemovableSingularityLean.LocalGeometry.SVWeightedProduct
import RemovableSingularityLean.LocalGeometry.SVTransfer
import RemovableSingularityLean.LocalGeometry.SVGlue
import Mathlib.Tactic.Ring

/-!
# Testing the tangential radial field

§3. Work with the ambient position covector on each
chart. The coefficient of the derivative of a partition function
is the same tangential covector on every overlap.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter InnerProductSpace
open scoped Topology

open Metric Set MeasureTheory LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "μ" => surfaceMeasure E3

theorem growth_radial_ibp {M k : Set E3} {N : E3 → E3} {f : E3 → Fin 2 → E3}
    {u : E3 → ℝ} (hM : MeasurableSet M)
    (hcov : ∀ y ∈ M, ∃ p : SVPatch M N, y ∈ p.O)
    (hf : ∀ y ∈ M, Orthonormal ℝ (f y) ∧ ∀ i, ⟪N y, f y i⟫ = 0)
    (hk : IsCompact k) (hkm : k ⊆ M)
    (hu : ContDiff ℝ 1 u) (ht : M ∩ tsupport u ⊆ k) :
    let D := fun y => ⟪y,svProj (N y) (gradient u y)⟫ + u y *
      (2 - (∑ i, ⟪f y i, svShape M N y (f y i)⟫) * ⟪y,N y⟫)
    IntegrableOn D M μ ∧ (∫ y in M, D y ∂μ) = 0 := by
  intro D
  let C := fun y => u y • (innerSL ℝ y).comp (svProj (N y))
  refine sv_glue (C := C) hM hcov hk hkm ?_ ?_
  · intro y hy hyk
    have hz : y ∉ tsupport u := fun h => hyk (ht ⟨hy,h⟩)
    simp [C,D,image_eq_zero_of_notMem_tsupport hz,gradient,fderiv_of_notMem_tsupport ℝ hz]
  intro p w hw hw'
  let R := fun y => w y * D y + C y (gradient w y)
  obtain ⟨v,hv,hkc,hv',hvw⟩ := sv_pull_weight p hw hw'
  have hc x hx : ContDiffAt ℝ 1 (u ∘ p.X) x :=
    hu.contDiffAt.comp _ ((p.hc x hx).of_le (by decide))
  obtain ⟨hi,hz⟩ := growth_radial_integral p (u := v * (u ∘ p.X))
    (R := fun x => joArea p.X x * R (p.X x)) (fun x hx => (hv x hx).mul (hc x hx))
    hkc.mul_right (tsupport_mul_subset_left.trans hv') (by
      intro x hx
      have h := ball_subset_closedBall hx
      obtain ⟨he,htan⟩ := hf _ (sv_patch_mem p hx).1
      rw [growth_radial_chart (u := v * (u ∘ p.X)) p hx ((hv x h).mul (hc x h)) he htan,
        sv_grad_mul (hv x h) (hc x h),sv_smooth_grad p hx hu,(hvw x hx).2,
        Pi.mul_apply,(hvw x hx).1,inner_add_right,real_inner_smul_right,real_inner_smul_right]
      have hC (y z : E3) : C y z = u y * ⟪y,svProj (N y) z⟫ := rfl
      simp only [R,D,hC,Function.comp_apply]
      ring)
  refine sv_area_zero p hM ?_ hi hz
  intro y _ hy
  have hw₀ : y ∉ tsupport w := mt (@hw' y) hy
  simp [image_eq_zero_of_notMem_tsupport hw₀,gradient,fderiv_of_notMem_tsupport ℝ hw₀]

end RemovableSingularityLean.RemovalCriteria
