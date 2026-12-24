/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSwitchTrace
public import RemovableSingularityLean.Weights.BandSwitchBias
public import RemovableSingularityLean.Weights.BandRaise
import Mathlib.Tactic.Ring

/-!
# The signed contribution from one moving switch

§6. Contract the difference of the two vector traces
with the actual raised differential of the switch location. The
negative divergence and the bias density give the factor −2.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {s : Finset ℝ} {m k : ℝ → ℝ} {L J θ T d A D : ℝ}
variable {P : Bilin} {Y : ℝ → E3} {b : ℝ × ℝ}

variable {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3}
  {p n : E3 → E3} {a : ℝ → E3 → ℝ} {W : E3 → ℝ}

theorem band_switch_identity (hx : 0 < ‖x‖) (hf : bandFrame S M δ i x p n s a)
    (hm : ∀ z ∈ s, 0 < m z) (hb : b ∈ switchPairs s 0 T)
    (hk : ContDiff ℝ 1 k) (hi : Integrable k) (hd : Integrable (deriv k))
    (θ : ℝ) (P : Bilin) :
    let Y := fun y => bandRaise x (bandHeightForm p a x y)
    let V := fun u => entryDrop s m k θ T 0 b.1 u • Y b.1 +
      entryDrop s m k θ T 0 b.2 u • Y b.2
    let du := bandRaise x (fderiv ℝ (fun z => (0 - a b.2 z) / (a b.1 z - a b.2 z)) x)
    ∃ u : Bias, (u : ℝ) = (0 - b.2) / (b.1 - b.2) ∧
      ∃ l r : E3, Tendsto V (𝓝[<] u) (𝓝 l) ∧ Tendsto V (𝓝[>] u) (𝓝 r) ∧
        -2 * P (l-r) du = bandSwitchFactor P Y b * switchRectangle s m k θ b +
          bandSwitchFactor P Y b * switchRectangle s m (deriv k) θ b := by
  intro Y V du
  have h0 := hf.2.2.2.2.2.2.2.1
  have hu := (Finset.mem_filter.mp hb).2.2.2.1
  let u : Bias := ⟨_,Ioo_subset_Icc_self hu⟩
  obtain ⟨l,r,hl,hr,he⟩ := band_switch_trace hm h0 hb hk hi θ Y (u := u) rfl
  refine ⟨u,rfl,l,r,hl,hr,?_⟩
  have he' : du = ((u : ℝ) * (1-(u : ℝ))) • -(Y b.1 - Y b.2) := by
    unfold du
    rw [(band_switch_bias hx hf hb).fderiv,map_smul,map_sub,neg_sub]
  rw [he,he',band_switch_drop hm h0 hb hk hi hd θ,map_smul,smul_eq_mul,
    map_neg,map_smul,smul_apply,smul_eq_mul]
  unfold bandSwitchFactor
  dsimp only [u]
  ring

end RemovableSingularityLean.Weights
