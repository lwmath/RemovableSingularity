/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRadiusCut
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import RemovableSingularityLean.IntrinsicFlux.FluxCore
import RemovableSingularityLean.OneSidedCurvature.MassDistances
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The common cutoff on the surface

§5. Use the doubled cores to select a center.
They are disjoint, and the transition has already ended before
the boundary of the original core. The cutoff is one
in the exterior relative neighborhood of any exterior point.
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

local notation "R" => cappedRadius
local notation "δ" => intrinsicEDist

/-- Cut off the angular correction only on the cores. -/
@[expose] noncomputable def fluxCoreWeight (S P : Set E3) (d k : ℝ) (x : E3) : ℝ := by
  classical
  exact if h : ∃ p ∈ P, δ S p x ≤ E (2 * (k * R S d p / 20)) then
    fluxRadiusCut ((δ S h.choose x).toReal / (k * R S d h.choose / 20))
  else 1

variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

theorem flux_core_weight_bounds (S P : Set E3) (d k : ℝ) (x : E3) :
    fluxCoreWeight S P d k x ∈ Icc (0:ℝ) 1 := by
  unfold fluxCoreWeight
  split
  · exact flux_radius_cut.2.1 _
  exact ⟨zero_le_one,le_rfl⟩

theorem flux_core_weight_local (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {x p : E3} (hx : x ∈ S) (hp : p ∈ P)
    (hdist : δ S p x ≤ E (k * R S d p / 20)) :
    let l := k * R S d p / 20
    ∀ᶠ y in 𝓝[S] x, fluxCoreWeight S P d k y = fluxRadiusCut ((δ S p y).toReal / l) := by
  intro l
  have hPS : P ⊆ S := hsel.2.1.trans inter_subset_left
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS hp))) (by norm_num)
  have hlt : δ S p x < E (2*l) := hdist.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (show l < 2*l by linarith only [hl]))
  filter_upwards [(mass_distance_continuous hs p x hx).tendsto.eventually (gt_mem_nhds hlt)]
    with y hy
  have h : ∃ q ∈ P, δ S q y ≤ E (2 * (k * R S d q / 20)) := ⟨p,hp,le_of_lt hy⟩
  have he : h.choose = p := by
    obtain ⟨hq,hq'⟩ := h.choose_spec
    have hc := flux_core_unique hs hPS hd hk hsel.2.2.2.1 hp (le_of_lt hy)
    have hc' := flux_core_unique hs hPS hd hk hsel.2.2.2.1 hq hq'
    exact Classical.byContradiction fun hn => (hc.2 _ hq hn).ne (hc.1.symm.trans hc'.1)
  unfold fluxCoreWeight
  rw [dite_eq_left h,he]

theorem flux_core_weight_exterior (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {x : E3} (hx : x ∈ fluxOmega S P d k) :
    ∀ᶠ y in 𝓝[S] x, fluxCoreWeight S P d k y = 1 := by
  have hu : ∀ᶠ y in 𝓝[S] x, ∀ p ∈ P, E (k * R S d p / 20) < δ S p y :=
    (eventually_all_finite hsel.1).mpr fun p hp =>
      (mass_distance_continuous hs p x hx.1).tendsto.eventually (lt_mem_nhds (hx.2 p hp))
  filter_upwards [hu] with y hy
  unfold fluxCoreWeight
  split
  · rename_i h
    obtain ⟨hp,hp'⟩ := h.choose_spec
    have hl := div_pos (mul_pos hk (cappedRadius_pos hs hd (hsel.2.1 hp).1))
      (by norm_num : (0:ℝ) < 20)
    have hf := ne_of_lt (hp'.trans_lt ENNReal.ofReal_lt_top)
    have hlt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hf).mpr (hy _ hp)
    rw [ENNReal.toReal_ofReal hl.le] at hlt
    exact flux_radius_cut.2.2.2.1 _ ((le_div_iff₀ hl).mpr (by linarith only [hl,hlt]))
  rfl
end RemovableSingularityLean.IntrinsicFlux
