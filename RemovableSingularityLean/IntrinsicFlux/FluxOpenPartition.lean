/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxOpenAngles
import RemovableSingularityLean.IntrinsicFlux.FluxLevelIntervals
public import RemovableSingularityLean.IntrinsicFlux.FluxLevelDisintegration
import Mathlib.Order.Interval.Set.OrderIso

/-!
# Arclength endpoints of the open arcs in a fan

§5. Use a fixed countable index set for all levels.
The angular and arclength endpoints are measurable. Only the single
seam point may be missing from the chart on any given level.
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

theorem flux_open_partition {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {ν : E3 → E3} {ε : fluxContributing S P V d k → ℝ}
    {a : fluxContributing S P V d k → ℝ → ℝ ≃o ℝ}
    (hc : FluxLevelCharts S V P d k ν A T ε a) (p : fluxContributing S P V d k) :
    let l := k * cappedRadius S d p / 20
    let I := fluxOpenAngles (ε p) l (T p)
    let J := fluxLevelDomain (a p) (ε p) l (T p)
    ∃ b c : ℕ → ℝ → ℝ,
      let B := fun n r => a p r (b n r)
      let C := fun n r => a p r (c n r)
      let D := fun n r => Ioo (B n r) (C n r)
      (∀ n, Measurable (b n) ∧ Measurable (c n) ∧ Measurable (B n) ∧ Measurable (C n)) ∧
      ∀ r, I r = ⋃ n, Ioo (b n r) (c n r) ∧
        (∀ n, b n r < c n r → -π ≤ b n r ∧ c n r ≤ π ∧ b n r ∉ I r ∧ c n r ∉ I r) ∧
        (∀ n m, n ≠ m → Disjoint (D n r) (D m r)) ∧
        (⋃ n, D n r) ⊆ J r ∧ J r ⊆ insert (a p r (ε p * π)) (⋃ n, D n r) := by
  intro l I J
  obtain ⟨hε,ha,_⟩ := hc.1 p
  have ht := (flux_turn_continuous hs hproper ho hd hk hsel p.property).2.2.1
  have he := (flux_turn_lipschitz hs hproper ho hd hk hsel p.property).2.2.1
  obtain ⟨ho',hj⟩ := flux_open_angles l hε ht he
  obtain ⟨b,c,hm,h⟩ := flux_level_intervals ho' (fun _ _ h => h.1)
  have hme := (flux_level_clock (A p) l d (ε p) (a p) ha).1
  refine ⟨b,c,?_,?_⟩
  · intro n
    exact ⟨(hm n).1,(hm n).2,hme.comp (measurable_id.prodMk (hm n).1),
      hme.comp (measurable_id.prodMk (hm n).2)⟩
  intro r
  obtain ⟨hI,hdis,hen⟩ := h r
  have hi := hj (a p) r
  rw [hI,image_iUnion] at hi
  simp only [OrderIso.image_Ioo] at hi
  refine ⟨hI,hen,?_,hi⟩
  intro n m hnm
  apply disjoint_left.mpr
  intro x hx hy
  exact disjoint_left.mp (hdis n m hnm)
    (show (a p r).symm x ∈ Ioo (b n r) (c n r) from
      ⟨(a p r).lt_symm_apply.mpr hx.1,(a p r).symm_apply_lt.mpr hx.2⟩)
    ⟨(a p r).lt_symm_apply.mpr hy.1,(a p r).symm_apply_lt.mpr hy.2⟩

end RemovableSingularityLean.IntrinsicFlux
