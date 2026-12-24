/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSwitchFactor
public import RemovableSingularityLean.OrderedLine.PerturbLimits
import Mathlib.Tactic.Module

/-!
# Signed one-sided traces of the two exchanging labels

§6. At the interior switch the positive atom is first
on the left. The two coefficient jumps have opposite signs.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {s : Finset ℝ} {m k : ℝ → ℝ} {L J θ T d A D : ℝ}
variable {P : Bilin} {Y : ℝ → E3} {b : ℝ × ℝ}

theorem band_switch_trace (hm : ∀ z ∈ s, 0 < m z) (hx : (0:ℝ) ∈ s)
    (hb : b ∈ switchPairs s 0 T) (hk : ContDiff ℝ 1 k) (hi : Integrable k)
    (θ : ℝ) (Y : ℝ → E3) {u : Bias} (hu : (u : ℝ) = (0 - b.2) / (b.1 - b.2)) :
    let V := fun u => entryDrop s m k θ T 0 b.1 u • Y b.1 +
      entryDrop s m k θ T 0 b.2 u • Y b.2
    ∃ l r : E3, Tendsto V (𝓝[<] u) (𝓝 l) ∧ Tendsto V (𝓝[>] u) (𝓝 r) ∧
      l - r = bandSwitchDrop s m k θ b • (Y b.1 - Y b.2) := by
  intro V
  obtain ⟨hb',hp,hn,_,ht⟩ := Finset.mem_filter.mp hb
  obtain ⟨hp',hn'⟩ := Finset.mem_product.mp hb'
  obtain ⟨h₁,h₂,h₃,h₄,_,_⟩ := tendsto_entryDrop_switch hm hx hi hk θ hp hn hp' hn' hu ht
  refine ⟨_,_,(h₁.smul tendsto_const_nhds).add (h₃.smul tendsto_const_nhds),
    (h₂.smul tendsto_const_nhds).add (h₄.smul tendsto_const_nhds),?_⟩
  let d := (b.1-b.2)^θ
  let σ := switchMass s m b
  have he : massDrop k d (σ + m b.1) (m b.2) - massDrop k d σ (m b.2) =
      -bandSwitchDrop s m k θ b := by
    unfold bandSwitchDrop
    rw [← neg_sub,← massDrop_switch]
  rw [add_sub_add_comm,← sub_smul,← sub_smul,he,neg_smul,smul_sub,sub_eq_add_neg]
  rfl

end RemovableSingularityLean.Weights
