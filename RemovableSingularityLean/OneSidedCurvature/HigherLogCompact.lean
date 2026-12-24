/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity

/-!
# Integrability on the support of a logarithmic test

§4. Continuous factors are bounded on a compact support of
finite area. Local square integrability suffices for the paired fields,
and only local integrability is used for the divergence density.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

variable {μ : Measure E3} {K : Set E3} {η : ℝ} {V ζ f : E3 → ℝ} {L Y G : E3 → E3}

private theorem higher_compact_memLp {F : Type*} [NormedAddCommGroup F] {w : E3 → F}
    (hk : IsCompact K) (hm : μ K < ⊤) (hw : ContinuousOn w K) (p : ℝ≥0∞) :
    MemLp w p (μ.restrict K) := by
  have : IsFiniteMeasure (μ.restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hw
  refine MemLp.of_bound (hw.aestronglyMeasurable hk.measurableSet) C ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx using hC x hx

theorem higher_log_integrable (hη : 0 < η) (hk : IsCompact K) (hm : μ K < ⊤)
    (hv : ContinuousOn V K) (hz : ContinuousOn ζ K) (hg : ContinuousOn G K)
    (hl : MemLp L 2 (μ.restrict K)) (hy : MemLp Y 2 (μ.restrict K)) (hf : IntegrableOn f K μ) :
    IntegrableOn (fun x => V x ^ η * ζ x ^ 2 * ‖L x‖ ^ 2) K μ ∧
    IntegrableOn (fun x => V x ^ (2 + η) * ζ x ^ 2) K μ ∧
    IntegrableOn (fun x => V x ^ η * ‖G x‖ ^ 2) K μ ∧
    IntegrableOn (fun x => V x ^ η * (ζ x ^ 2 * f x +
      ⟪Y x, (η * ζ x ^ 2) • L x + (2 * ζ x) • G x⟫)) K μ := by
  have hp := hv.rpow_const (fun _ _ => Or.inr hη.le)
  refine ⟨IntegrableOn.continuousOn_mul (hp.mul (hz.pow 2)) hl.norm.integrable_sq hk, ?_, ?_, ?_⟩
  · exact memLp_one_iff_integrable.mp (higher_compact_memLp hk hm
      ((hv.rpow_const (fun _ _ => Or.inr (by positivity : 0 ≤ 2 + η))).mul (hz.pow 2)) 1)
  · exact memLp_one_iff_integrable.mp (higher_compact_memLp hk hm (hp.mul (hg.norm.pow 2)) 1)
  let W := fun x => (η * ζ x ^ 2) • L x + (2 * ζ x) • G x
  have hw : MemLp W 2 (μ.restrict K) := by
    have hu := higher_compact_memLp hk hm
      (continuousOn_const (c := η) |>.mul (hz.pow 2)) ∞
    have hg' := higher_compact_memLp hk hm
      ((continuousOn_const (c := (2 : ℝ)) |>.mul hz).smul hg) 2
    exact (hu.smul hl).add hg'
  have hi : IntegrableOn (fun x => ⟪Y x, W x⟫) K μ := by
    refine (hy.norm.integrable_mul hw.norm).mono'
      (hy.aestronglyMeasurable.inner hw.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun _ => norm_inner_le_norm _ _
  exact IntegrableOn.continuousOn_mul hp
    ((IntegrableOn.continuousOn_mul (hz.pow 2) hf hk).add hi) hk

end RemovableSingularityLean.OneSidedCurvature
