/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxFan
public import RemovableSingularityLean.IntrinsicFlux.FluxRadial
public import RemovableSingularityLean.IntrinsicFlux.FluxTerminal
public import RemovableSingularityLean.IntrinsicFlux.FluxConormal

/-!
# Two minimizing rays at a common endpoint

§5. For distinct minimizing segments the terminal
velocities determine a nonzero jump, including when both rays come
from the same center. Compute the two traces with opposite conormals.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open scoped RealInnerProductSpace

variable {S P U : Set E3} {γ β V W : ℝ → E3} {a b d₁ d₂ r₁ r₂ d k : ℝ}

theorem flux_pair (hs : embedded_surface S) (hprop : proper_in S U) (ho : IsOpen U)
    (hPS : P ⊆ S) (hd : 0 < d) (hk : 0 < k)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q)
    (hp : γ 0 ∈ P) (hq : β 0 ∈ P)
    (hγ : ∀ t ∈ Ioo (-d₁) r₁, MassUnitAt S γ V t)
    (hβ : ∀ t ∈ Ioo (-d₂) r₂, MassUnitAt S β W t)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (ha : a ∈ Ico 0 r₁) (hb : b ∈ Ico 0 r₂)
    (hm : ∀ t ∈ Icc 0 a, fluxEnvelope S P d k (γ t) = fluxCost S d k (γ 0) (γ t))
    (hn : ∀ t ∈ Icc 0 b, fluxEnvelope S P d k (β t) = fluxCost S d k (β 0) (β t))
    (he : D S (γ 0) (γ a) = E a) (hf : D S (β 0) (β b) = E b)
    (hx : γ a = β b) (hne : a ≠ b ∨ ¬ EqOn γ β (Icc 0 a)) :
    let ν := NormedSpace.normalize (V a - W b)
    0 < ‖V a - W b‖ ∧ ‖ν‖ = 1 ∧ ⟪V a,ν⟫ = ‖V a - W b‖ / 2 ∧
      ⟪W b,-ν⟫ = ‖V a - W b‖ / 2 ∧
      ∀ c₁ c₂ : ℝ, ⟪c₁ • V a,ν⟫ + ⟪c₂ • W b,-ν⟫ = (c₁ + c₂) / 2 * ‖V a - W b‖ := by
  have hv : V a ≠ W b := by
    intro hv
    obtain ⟨_,ht,hu,_⟩ := flux_terminal hs hprop ho hPS hd hk hsep hp hq hγ hβ hd₁ hd₂
      ha hb hm hn he hf hx hv
    exact hne.elim (fun h => h ht) (fun h => h hu)
  obtain ⟨hν,_,h₁,h₂,hflux⟩ := flux_conormal
    (hγ a ⟨(neg_lt_zero.mpr hd₁).trans_le ha.1,ha.2⟩).2.1
    (hβ b ⟨(neg_lt_zero.mpr hd₂).trans_le hb.1,hb.2⟩).2.1 hv
  exact ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hv),hν,h₁,h₂,hflux⟩

end RemovableSingularityLean.IntrinsicFlux
