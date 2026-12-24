/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxInjective
public import RemovableSingularityLean.IntrinsicFlux.FluxGeodesic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The radial segment on a doubled core

§5. The doubled core lies strictly inside the uniform
injectivity radius. Its center is the only minimizer, and the
minimizing segment is unique among all paths of speed at most one.
The shifted radius grows by the elapsed time along the whole segment.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

theorem flux_radial {S P U K : Set E3} {p x : E3} {d k : ℝ}
    (hs : embedded_surface S) (hprop : proper_in S U) (ho : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hm : ∀ w ∈ S, D S p w ≤ E d → w ∈ K)
    (hd : 0 < d) (hd' : d ≤ 1 / 8) (hk : 0 < k) (hk' : k ≤ 1 / 128)
    (hPS : P ⊆ S)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q)
    (hp : p ∈ P) (hx : D S p x ≤ E (2 * (k * R S d p / 20))) :
    let T := (D S p x).toReal
    fluxEnvelope S P d k x = fluxCost S d k p x ∧
    (∀ q ∈ P, q ≠ p → fluxCost S d k p x < fluxCost S d k q x) ∧
    0 ≤ T ∧ T < R S d p / 512 ∧ D S p x = E T ∧
    ∃ γ : ℝ → E3, γ 0 = p ∧ γ T = x ∧ MapsTo γ (Icc 0 T) (S ∩ K) ∧
      LipschitzOnWith 1 γ (Icc 0 T) ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → D S (γ a) (γ b) = E (b - a)) ∧
      (0 < T → IsLocallyUnitGeodesic S γ T) ∧
      (∀ t ∈ Icc 0 T, fluxRadius S P d k (γ t) = k * R S d p / 20 + t ∧
        fluxEnvelope S P d k (γ t) = fluxCost S d k p (γ t) ∧
        ∀ q ∈ P, q ≠ p → fluxCost S d k p (γ t) < fluxCost S d k q (γ t)) ∧
      ∀ β : ℝ → E3, β 0 = p → β T = x → MapsTo β (Icc 0 T) S →
        LipschitzOnWith 1 β (Icc 0 T) → EqOn γ β (Icc 0 T) := by
  obtain ⟨hmin, hunique⟩ := flux_core_unique hs hPS hd hk hsep hp hx
  have hr := cappedRadius_pos hs hd (hPS hp)
  have hshort : 2 * (k * R S d p / 20) < R S d p / 512 := by
    linarith only [hr, mul_le_mul_of_nonneg_right hk' hr.le]
  have hb : D S p x < E d := hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hd).mpr
    (by linarith only [hshort, hr, cappedRadius_le_cap hd.le S p]))
  obtain ⟨T, γ, ht, _, he, h0, hT, hγ, hl, hsub, hg, hseg⟩ :=
    flux_geodesic hs hprop ho hK hKU (fun w hw h => hm w hw h.le) hd hk (hPS hp) hp hmin hb
  have htime : (D S p x).toReal = T := by rw [he, ENNReal.toReal_ofReal ht]
  have hlt : T < R S d p / 512 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp
    (he.symm.trans_lt (hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hshort)))
  dsimp only
  rw [htime]
  refine ⟨hmin, hunique, ht, hlt, he, γ, h0, hT, hγ, hl, hsub, hg, ?_, ?_⟩
  · intro t h
    have ha := hsub 0 t le_rfl h.1 h.2
    rw [h0, sub_zero] at ha
    have hcore := ha.trans_le ((ENNReal.ofReal_le_ofReal h.2).trans (he.symm.trans_le hx))
    exact ⟨(hseg t h).1, flux_core_unique hs hPS hd hk hsep hp hcore⟩
  intro β hβ₀ hβT hβ hlβ
  exact flux_injective hs (hPS hp) (hprop.isCompact_inter hK hKU) inter_subset_left hd hd'
    (fun w hw h => ⟨hw, hm w hw h⟩) ht hlt h0 hβ₀ (hT.trans hβT.symm)
    (hγ.mono_right inter_subset_left) hβ hl hlβ (by rwa [hT])

end RemovableSingularityLean.IntrinsicFlux
