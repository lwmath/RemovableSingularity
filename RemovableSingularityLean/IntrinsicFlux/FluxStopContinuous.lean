/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxStopUpper
public import RemovableSingularityLean.IntrinsicFlux.FluxDouble
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Continuity of the first interface time

For any time strictly before the endpoint, the compact interval from
the common positive lower bound up to that time stays away from the
interface for nearby angles. This gives lower semicontinuity.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology OneSidedCurvature
open scoped Real

theorem flux_stop_continuous {S : Set E3} {s : E3 → ℝ} {d δ l : ℝ}
    {A : ℝ × ℝ → E3 × E3} {T : ℝ → ℝ} {I : Set ℝ}
    (hδ : 0 < δ) (hl : 0 < l) (hA : MassFlowOn S A (Ioo (-δ) (2 * d)))
    (hu : UpperSemicontinuousOn T I)
    (ht : ∀ θ ∈ I, T θ ∈ Ico (2 * l) (2 * d) ∧ (A (T θ,θ)).1 ∈ fluxInterface S s)
    (hi : ∀ θ ∈ I, ∀ t ∈ Ioo 0 (T θ),
      ∀ᶠ y in 𝓝[S] (A (t,θ)).1, y ∉ fluxInterface S s) :
    ContinuousOn T I := by
  refine continuousOn_iff_lower_upperSemicontinuousOn.mpr ⟨?_,hu⟩
  intro θ hθ a ha
  have hfree : ∀ᶠ φ in 𝓝 θ, ∀ t ∈ Icc (2 * l) a, (A (t,φ)).1 ∉ fluxInterface S s := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro t ht'
    have hpos := (mul_pos zero_lt_two hl).trans_le ht'.1
    have hlt := ht'.2.trans_lt ha
    have hmem : t ∈ Ioo (-δ) (2 * d) :=
      ⟨(neg_lt_zero.mpr hδ).trans hpos, hlt.trans (ht θ hθ).1.2⟩
    have hc : Tendsto (fun z : ℝ × ℝ => (A (z.2,z.1)).1) (𝓝 (θ,t)) (𝓝[S] (A (t,θ)).1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · exact (hA t hmem θ).2.continuousAt.fst.tendsto.comp
          (continuous_snd.prodMk continuous_fst).continuousAt.tendsto
      · filter_upwards [continuous_snd.continuousAt.eventually (isOpen_Ioo.eventually_mem hmem)]
          with z hz
        exact (hA z.2 hz z.1).1.1
    exact hc.eventually (hi θ hθ t ⟨hpos,hlt⟩)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hfree] with φ hφ hf
  exact lt_of_not_ge fun hle => hf (T φ) ⟨(ht φ hφ).1.1,hle⟩ (ht φ hφ).2

end RemovableSingularityLean.IntrinsicFlux
