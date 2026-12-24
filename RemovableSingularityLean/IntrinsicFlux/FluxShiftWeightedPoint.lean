/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftVariation
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftProduct
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftAverage

/-!
# Moving the test inside a translated weight

§5. Transfer the test to the destination and use
the same arclength error for the terminal time and the average.
Unavailable times contribute zero.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem flux_shift_weighted_point {ι : Type} {L : ι → ℝ → ℝ} {g : ι → Q → E3}
    {B : Set ℝ} {f : E3 → ℝ} {w : E3 → ℝ≥0∞}
    (hb : ∀ r ∈ B, FluxArcBound L g f w r)
    {R : ℝ → E3 → E3 → Prop} (hm : FluxShiftMap R)
    (hR : R ∈ ({FluxShiftRel L g B,fun t x y => FluxShiftRel L g B t y x} :
      Set (ℝ → E3 → E3 → Prop)))
    {s : E3 → ℝ} {h v : E3 → ℝ≥0∞} (hv : Measurable v) {C : ℝ≥0∞}
    {x : E3} (hs : 0 ≤ s x)
    (hy : ∀ t y, R t x y → v y = E |f y| * h y ∧ h y ≤ C / E (s x)) :
    let D₀ := fluxShiftIntegral R s w x / E (s x)
    let T := fun r => 2*π*r
    E |f x| * (fluxShiftIntegral R s h x / E (s x)) ≤
      E (2*π) * (fluxShiftMean R s v x + C*D₀) ∧
    E |f x| * fluxShiftPull R s T h x ≤ fluxShiftPull R s T v x + C*D₀ := by
  intro D₀ T
  let W := fun (a : E3 → ℝ≥0∞) (u : ℝ) => fluxShiftPull R s (fun _ => u) a x
  have he (u) (hu : u ≤ 2*π*s x) : E |f x| * W h u ≤ W v u + C*D₀ := by
    by_cases hd : (u,x) ∈ fluxShiftDomain R
    · let y := fluxShiftPoint R (u,x)
      have hxy : R u x y := (hm.2.2.1 u x y).mpr ⟨hd,rfl⟩
      have h₀ : E |f x| ≤ E |f y| + fluxShiftIntegral R s w x := by
        have h₁ : |f x| ≤ |f y| + |f y - f x| := by
          simpa only [sub_sub_cancel,abs_neg] using abs_sub (f y) (f y - f x)
        refine (ENNReal.ofReal_le_ofReal h₁).trans ?_
        rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact add_le_add le_rfl (flux_shift_variation hb hm hR hu hxy)
      obtain ⟨he,hc⟩ := hy u y hxy
      unfold W fluxShiftPull
      rw [indicator_of_mem hd,indicator_of_mem hd,Function.comp_apply,Function.comp_apply]
      exact (flux_shift_product h₀ hc).trans_eq (by rw [← he])
    simp only [W,fluxShiftPull,indicator_of_notMem hd,mul_zero,zero_le]
  have hvm : Measurable (W v) := ((hv.comp hm.2.1).indicator hm.1).comp
    (measurable_id.prodMk measurable_const)
  exact ⟨flux_shift_average (h := W h) hs hvm (fun u hu => he u hu.2),he _ le_rfl⟩

end RemovableSingularityLean.IntrinsicFlux
