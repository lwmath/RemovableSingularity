/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCompare
import RemovableSingularityLean.IntrinsicFlux.FluxSelect
import RemovableSingularityLean.IntrinsicFlux.FluxContact
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max

/-!
# A finite family realizing the shifted radius

§5. It suffices to select among cap points and points of
exact contact with the reciprocal curvature obstacle. The same family
controls every point whose intrinsic d-ball lies in the compact window.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

/-- The real shifted radius. Only used where the envelope is finite. -/
@[expose] noncomputable def fluxRadius (S P : Set E3) (d k : ℝ) (x : E3) : ℝ :=
  (fluxEnvelope S P d k x).toReal

theorem flux_radius_lipschitz {S P : Set E3} {d k : ℝ} {x y : E3}
    (hx : fluxEnvelope S P d k x < ⊤) (hy : fluxEnvelope S P d k y < ⊤) :
    edist (fluxRadius S P d k x) (fluxRadius S P d k y) ≤ D S x y := by
  have hn (z : E3) : 0 ≤ fluxRadius S P d k z := ENNReal.toReal_nonneg
  rw [edist_dist, Real.dist_eq, abs_eq_max_neg, neg_sub, ENNReal.ofReal_max,
    ENNReal.ofReal_sub _ (hn y), ENNReal.ofReal_sub _ (hn x), fluxRadius, fluxRadius,
    ENNReal.ofReal_toReal hx.ne, ENNReal.ofReal_toReal hy.ne]
  refine max_le (tsub_le_iff_left.mpr ?_) (tsub_le_iff_left.mpr ?_)
  · rw [intrinsicEDist_comm]
    exact flux_envelope_step S P d k x y
  · exact flux_envelope_step S P d k y x

/-- The minimum is attained, even if some centers are unreachable. -/
theorem flux_realize {S P : Set E3} {d k : ℝ} {x : E3} (hP : P.Finite)
    (hx : fluxEnvelope S P d k x < ⊤) :
    ∃ p ∈ P, D S p x < ⊤ ∧ fluxEnvelope S P d k x = fluxCost S d k p x := by
  classical
  have hn : P.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h] at hx
    simp [fluxEnvelope] at hx
  obtain ⟨p,hp,hmin⟩ := hP.toFinset.exists_min_image (fun p => fluxCost S d k p x)
    (by simpa using hn)
  have hp' := hP.mem_toFinset.mp hp
  have he : fluxEnvelope S P d k x = fluxCost S d k p x :=
    le_antisymm (iInf₂_le p hp') (le_iInf₂ fun q hq => hmin q (hP.mem_toFinset.mpr hq))
  refine ⟨p,hp',?_,he⟩
  exact lt_of_le_of_lt (le_add_of_nonneg_left bot_le) (he.symm.trans_lt hx)

theorem flux_centers {S K : Set E3} {d k : ℝ} (hs : embedded_surface S)
    (hK : IsCompact K) (hKS : K ⊆ S) (hd : 0 < d) (hk : 0 < k) (hk' : k < 1 / 10) :
    ∃ P : Set E3, P.Finite ∧ P ⊆ K ∧
      (∀ p ∈ P, R S d p = d ∨ R S d p * (1 + gapBaseCurvature S p) = 1) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q) ∧
      ∀ x ∈ S, (∀ z ∈ S, D S x z < E d → z ∈ K) →
        fluxEnvelope S P d k x < ⊤ ∧ k * R S d x / 20 ≤ fluxRadius S P d k x ∧
        fluxRadius S P d k x ≤ 5 / 4 * R S d x ∧
        fluxRadius S P d k x ≤ (1 + 2*k + k/20) * d ∧ fluxRadius S P d k x < 2*d := by
  let A := {p ∈ K | R S d p = d ∨ R S d p * (1 + gapBaseCurvature S p) = 1}
  obtain ⟨P,hP,hA,hsep,hcov⟩ := flux_select hs hK hKS (show A ⊆ K from fun _ h => h.1) hd hk
  refine ⟨P,hP,fun _ hp => (hA hp).1,fun _ hp => (hA hp).2,hsep,?_⟩
  intro x hx hm
  obtain ⟨z,hz,hc,he⟩ := flux_contact hs hK hKS hd hx hm
  obtain ⟨p,hp,hm'⟩ := hcov z ⟨hz,hc⟩
  obtain ⟨hu,hcap⟩ := flux_envelope_upper hs hd hk hk' (hKS hz) hp (hKS (hA hp).1) he hm'
  have hf := hu.trans_lt ENNReal.ofReal_lt_top
  have hnr := cappedRadius_pos hs hd hx
  have hru : fluxRadius S P d k x ≤ 5 / 4 * R S d x := by
    simpa only [fluxRadius, ENNReal.toReal_ofReal (by positivity : 0 ≤ 5 / 4 * R S d x)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  refine ⟨hf,?_,hru,?_,?_⟩
  · simpa only [fluxRadius, ENNReal.toReal_ofReal (by positivity : 0 ≤ k * R S d x / 20)] using
      ENNReal.toReal_mono hf.ne (flux_envelope_lower S P d hk hk' x)
  · simpa only [fluxRadius, ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 + 2*k + k/20) * d)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hcap
  · linarith only [hru, cappedRadius_le_cap hd.le S x, hd]

end RemovableSingularityLean.IntrinsicFlux
