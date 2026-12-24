/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxDouble
import RemovableSingularityLean.IntrinsicFlux.FluxCore
import RemovableSingularityLean.OneSidedCurvature.MassDistances
import Mathlib.Tactic.Positivity

/-!
# An interface point is not a center

§5. Near a center the shifted minimum is bounded below
by its value at that center. An incoming unit segment would have
strictly smaller values immediately before reaching it.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

theorem flux_interface_not_center {S P : Set E3} {x : E3} {d k : ℝ}
    (hs : embedded_surface S) (hPS : P ⊆ S) (hd : 0 < d) (hk : 0 < k)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q)
    (hx : x ∈ fluxInterface S (fluxRadius S P d k)) : x ∉ P := by
  intro hp
  let l := k * R S d x / 20
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd hx.1)) (by norm_num)
  have he : D S x x < E (2*l) :=
    (intrinsicEDist_self hx.1).trans_lt (ENNReal.ofReal_pos.mpr (by positivity))
  have hr : fluxRadius S P d k x = l := by
    rw [fluxRadius,(flux_core_unique hs hPS hd hk hsep hp he.le).1,
      fluxCost,intrinsicEDist_self hx.1,add_zero,ENNReal.toReal_ofReal hl.le]
  apply hx.2
  rintro v ⟨γ,V,h0,_,hγ,heq⟩
  have hc : Tendsto γ (𝓝 0) (𝓝[S] x) := tendsto_nhdsWithin_iff.mpr
    ⟨h0 ▸ hγ.self_of_nhds.2.2.1.continuousAt,hγ.mono fun _ h => h.1⟩
  have ht := ((mass_distance_continuous hs x x hx.1).tendsto.comp hc).eventually
    (gt_mem_nhds he)
  have hn : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), t < 0 := self_mem_nhdsWithin
  obtain ⟨t,ht',ht0,hts⟩ := ((ht.filter_mono nhdsWithin_le_nhds).and
    (hn.and heq)).exists
  have hlt : t < 0 := ht0
  have hdist : D S x (γ t) < E (2*l) := ht'
  rw [hr,fluxRadius,(flux_core_unique hs hPS hd hk hsep hp hdist.le).1,fluxCost,
    ENNReal.toReal_add ENNReal.ofReal_ne_top (hdist.trans ENNReal.ofReal_lt_top).ne,
    ENNReal.toReal_ofReal hl.le] at hts
  exact ((add_lt_of_neg_right l hlt).not_ge
    ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans_eq hts)).elim

end RemovableSingularityLean.IntrinsicFlux
