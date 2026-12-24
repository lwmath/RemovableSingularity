/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxFanOrientation
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import RemovableSingularityLean.IntrinsicFlux.FluxFanNormal
import RemovableSingularityLean.IntrinsicFlux.FluxRegularJacobi

/-!
# Orientation of the selected polar cells

§5. The Jacobi lower bound keeps the angular column
nonzero on the full positive strip. Each contributing cell has a
single sign there.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria
open scoped RealInnerProductSpace

local notation "Q" => ℝ × ℝ
local notation "D" => fderiv ℝ

theorem flux_turn_orientation {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
      let L := D (fun z => (A p z).1) q
      let e := fluxOrientedFrame (ν (A p q).1) (A p q).2
      L (1,0) = e 0 ∧ L (0,1) = (ε * ‖L (0,1)‖) • e 1 ∧
        ⟪L (0,1),e 1⟫ = ε * ‖L (0,1)‖ ∧ q.1/2 ≤ ‖L (0,1)‖ := by
  obtain ⟨_,hPK,_,_,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  obtain ⟨a,b,δ,hδ,ha,hb,hab,hA,h0,_⟩ := (hfan p hp).1
  have hpos : ‖p‖ < 1 / 4 := mem_ball_zero_iff.mp (hK (hPK hp.1).2)
  obtain ⟨j,_,hj,_⟩ :=
    flux_regular_jacobi hs hproper ho hpos hδ hd hd' hG hsmall hA h0 ha hb hab hGauss
  have hflow : MassFlowOn S (A p) (Ioo 0 (2*d)) :=
    fun t ht => hA t ⟨(neg_lt_zero.mpr hδ).trans ht.1,ht.2⟩
  have hlen (q : Q) (hq : q.1 ∈ Ioo 0 (2*d)) :
      q.1/2 ≤ ‖D (fun z => (A p z).1) q (0,1)‖ := by
    obtain ⟨_,_,he,_,hl⟩ := hj q.2 q.1 ⟨hq.1.le,hq.2⟩
    rw [real_inner_self_eq_norm_sq] at he
    exact hl.trans_eq ((sq_eq_sq₀ (norm_nonneg _) ((half_pos hq.1).le.trans hl)).mp he).symm
  have hn := fun q hq => hν _ (flux_fan_normal (q := q) hs hν hδ hd' hpos hA
    (fun θ => congrArg Prod.fst (h0 θ)) hq).1
  obtain ⟨ε,hε,he⟩ := flux_fan_orientation hs hflow hn (fun q hq =>
    ⟨(half_pos hq.1).trans_le (hlen q hq),(hj q.2 q.1 ⟨hq.1.le,hq.2⟩).2.1⟩)
  refine ⟨ε,hε,fun q hq => ?_⟩
  obtain ⟨h₀,h₁,h₂⟩ := he q hq
  exact ⟨h₀,h₁,h₂,hlen q hq⟩


end RemovableSingularityLean.IntrinsicFlux
