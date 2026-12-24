/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxHitTurn
import RemovableSingularityLean.IntrinsicFlux.FluxDoubleJump

/-!
# The two incoming directions at a matched corner

§5. At a genuine cut, the two end labels are
distinct by the opposite signs of the oriented stopping derivatives.
Use the endpoint fiber to recover the full jump diameter.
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

theorem flux_hit_diameter {S V P U K : Set E3} {H d k : ℝ}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}
    (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    {ε : ↥(fluxContributing S P V d k) → ℝ}
    {p q : fluxContributing S P V d k} {r u v : ℝ} {x : E3}
    (hp : FluxArcEnd S (fluxRadius S P d k) (A p) (T p) (ε p)
      (k * cappedRadius S d p / 20) r false u x)
    (hq : FluxArcEnd S (fluxRadius S P d k) (A q) (T q) (ε q)
      (k * cappedRadius S d q / 20) r true v x)
    (hx : x ∈ fluxInterface S (fluxRadius S P d k)) (hb : closedBall x (13/4*d) ⊆ V) :
    let Y := fluxEndpoint A T
    ε p*u ∈ Ioo (-π) π ∧ ε q*v ∈ Ioo (-π) π ∧
      Metric.diam (fluxIncoming S (fluxRadius S P d k) x) =
        ‖(Y (p,ε p*u)).2 - (Y (q,ε q*v)).2‖ := by
  intro Y
  obtain ⟨hu,_,he,_,hn,_,hneg⟩ := hp.2.2.resolve_left (fun h => h.2.2.2 hx)
  obtain ⟨hv,_,he',_,_,_,hpos⟩ := hq.2.2.resolve_left (fun h => h.2.2.2 hx)
  refine ⟨hu,hv,?_⟩
  have hne : ((p : E3),ε p*u) ≠ ((q : E3),ε q*v) := by
    intro heq
    obtain ⟨hpq,ha⟩ := Prod.mk.inj heq
    have h : p = q := Subtype.ext hpq
    subst q
    change ε p * deriv (fluxClosedStop (T p)) (ε p*u) < 0 at hneg
    rw [ha] at hneg
    exact (not_lt_of_ge hneg.le) hpos
  have hu' := Ioo_subset_Ioc_self hu
  have hv' := Ioo_subset_Ioc_self hv
  rw [(flux_turn_lipschitz hs hproper ho hd hk hsel p.property).2.2.1 hu'] at he
  rw [(flux_turn_lipschitz hs hproper ho hd hk hsel q.property).2.2.1 hv'] at he'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,_,_,_,hpair⟩,_⟩ := hsel
  exact (flux_double_jump (hpair x hx hb).1 ((hpair x hx hb).2 hn).1
    ⟨p.property,hu'⟩ ⟨q.property,hv'⟩ hne he.symm he'.symm).2

end RemovableSingularityLean.IntrinsicFlux
