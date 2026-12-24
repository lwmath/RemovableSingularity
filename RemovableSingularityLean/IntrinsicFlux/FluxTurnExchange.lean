/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArcExchange
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import Mathlib.Tactic.Positivity

/-!
# Comparison across the first ties of the selected fans

§5. A nonzero label can occur only in the buffered
region. Away from the null set of vertex angles, the two distinct
arrivals exhaust each fiber there.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

local notation "Q" => ℝ × ℝ
local notation "R" => cappedRadius
local notation "D" => intrinsicEDist

theorem flux_turn_exchange {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {f : E3 → ℝ} (hf : LocallyLipschitzOn S f)
    (hbuf : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) (u v : E3 × ℝ → ℝ) :
    let Z := fluxContributing S P V d k
    let J := Z ×ˢ Ioc (-π) π
    let Y := fluxEndpoint A T
    let s := fluxRadius S P d k
    (∀ q ∈ J, f (Y q).1 = 0 → u q = 0 ∧ v q = 0) →
    (∀ q ∈ J, ∀ r ∈ J, q ≠ r → (Y q).1 = (Y r).1 →
      ¬ fluxVertex S s (Y q).1 → f (Y q).1 ≠ 0 → u q ≤ v r) →
    fluxLabelSum Z A T u ≤ fluxLabelSum Z A T v := by
  intro Z J Y s hzero hcmp
  obtain ⟨_,hPK,_,_,_,_,_,_,_,_,_,_,htr,⟨G,hG,_⟩,⟨hi,_,_,hn,hfib⟩,hfan,_,_,htest⟩ := hsel
  obtain ⟨N,γ,I,harc⟩ := (htest hf hbuf).1.1.1
  let l := fun p => k * R S d p / 20
  have he (q) (hq : q ∈ J) : s (Y q).1 = l q.1 + T q.1 q.2 ∧
      (Y q).1 ∈ fluxInterface S s := by
    obtain ⟨hT,ht,hx,_⟩ := (hfan q.1 hq.1).2.2.2.2 q.2 hq.2
    have hl := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK hq.1.1).1))
      (by norm_num : (0 : ℝ) < 20)
    exact ⟨(ht _ ⟨(mul_pos zero_lt_two hl).le.trans hT.1,hT.2⟩).mpr le_rfl,hx⟩
  refine flux_arc_exchange (l := l) htr harc u v hi hG (fun q hq => (he q hq).1) ?_ ?_
    (fun q hq r hr hne heq hx => hcmp q hq r hr hne heq hx.2.1 hx.2.2)
  · intro x hx
    obtain ⟨hb,h⟩ := hfib x hx.1 (hbuf x hx.1.1 hx.2.2)
    exact ⟨hb,(h hx.2.1).1⟩
  intro z
  filter_upwards [hn] with θ h hθ hw
  have hq : (z.val,θ) ∈ J := ⟨z.property,hθ⟩
  have hx := (he _ hq).2
  have hne : f (Y (z,θ)).1 ≠ 0 := fun h =>
    hw.elim (fun h' => h' (hzero _ hq h).1) (fun h' => h' (hzero _ hq h).2)
  exact ⟨hx,h hθ z z.property (hbuf _ hx.1 hne (mem_closedBall_self (by positivity))),hne⟩


end RemovableSingularityLean.IntrinsicFlux
