/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxJumpTrace
import RemovableSingularityLean.IntrinsicFlux.FluxCrossingPartition

/-!
# Counting the jump weight on the regular interface

§5. Use the same disjoint arcs as the jump trace. The
diameter of the incoming directions is measurable on each arc,
so the level counts integrate to at most the jump mass.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory
open scoped ENNReal

local notation "Q" => ℝ × ℝ
local notation "E" => ENNReal.ofReal

theorem flux_crossing_trace {S Z : Set E3} {s f : E3 → ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (h : FluxJumpTrace S Z s f A T) (hf : ContinuousOn f S) :
    let M := {x ∈ fluxInterface S s | ¬ fluxVertex S s x ∧ f x ≠ 0}
    let w := fun x => E (f x ^ 2 / s x * Metric.diam (fluxIncoming S s x))
    let N := fun r => ∑' x : {x // x ∈ M ∧ s x = r}, w x
    (∀ (γ : ℝ → E3) (t : ℝ), γ t ∈ M → DifferentiableAt ℝ γ t →
      DifferentiableAt ℝ (s ∘ γ) t → (∀ᶠ u in 𝓝 t, γ u ∈ S) →
      |deriv (s ∘ γ) t| ≤ ‖deriv γ t‖) →
    AEMeasurable N volume ∧ (∫⁻ r, N r) ≤ fluxTraceSum Z A T (fun x => f x ^ 2 / s x) := by
  intro M w N hb
  obtain ⟨hJ,_,_,hm,_⟩ := h
  obtain ⟨ι,γ,I,hg⟩ := hJ.1
  have hx (i t) (ht : t ∈ I i) : γ i t ∈ M := by
    unfold M
    rw [← hg.1]
    exact mem_iUnion.mpr ⟨i,t,ht,rfl⟩
  have hw (i) : Measurable ((I i).domRestrict (w ∘ γ i)) := by
    have hd := (hg.2.2 i).2.2.2
    have hc : ContinuousOn (γ i) (I i) :=
      fun t ht => (hd t ht).1.continuousAt.continuousWithinAt
    have hs : ContinuousOn (s ∘ γ i) (I i) :=
      fun t ht => (hd t ht).2.2.1.continuousAt.continuousWithinAt
    have h₁ := (continuousOn_iff_continuous_domRestrict.mp
      (hf.comp hc fun t ht => (hx i t ht).1.1)).measurable
    have h₂ := (continuousOn_iff_continuous_domRestrict.mp hs).measurable
    exact (((h₁.pow_const 2).div h₂).mul (hm hg i)).ennreal_ofReal
  have hspeed (i t) (ht : t ∈ I i) : |deriv (s ∘ γ i) t| ≤ ‖deriv (γ i) t‖ := by
    obtain ⟨hγ,_,hs,hu⟩ := (hg.2.2 i).2.2.2 t ht
    exact hb (γ i) t (hx i t ht) hγ hs hu
  obtain ⟨hmeas,hle⟩ := flux_crossing_partition (s := s) (w := w) hg.1 hg.2.1
    (fun i => ⟨(hg.2.2 i).1,(hg.2.2 i).2.2.1,fun t ht =>
      ((hg.2.2 i).2.2.2 t ht).2.2.1⟩) hw hspeed
  refine ⟨hmeas,hle.trans_eq ?_⟩
  rw [← hJ.2 hg]
  refine tsum_congr fun i => lintegral_congr fun t => ?_
  unfold w fluxWeightedDensity
  rw [← ENNReal.ofReal_mul' (norm_nonneg _),mul_assoc]

end RemovableSingularityLean.IntrinsicFlux
