/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArcSign

/-!
# Uniqueness of the initial and terminal labels

§5. At a seam use disjointness of the strict charts.
At a transverse cut, two different arrivals have opposite signs,
including when both labels have the same fan.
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

theorem flux_arc_unique {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g) :
    let Z := fluxContributing S P V d k
    let l := fun p => k * cappedRadius S d p / 20
    let s := fluxRadius S P d k
    ∀ p q : Z, ∀ (r : ℝ) (start : Bool) (u v : ℝ) (x : E3),
      FluxArcEnd S s (A p) (T p) (ε p) (l p) r start u x →
      FluxArcEnd S s (A q) (T q) (ε q) (l q) r start v x →
      p = q ∧ u = v := by
  intro Z l s p q r start u v x hp hq
  let τ := fun p => fluxClosedStop (T p)
  let Y := fluxEndpoint A T
  have he (p : Z) := (flux_turn_lipschitz hs hproper ho hd hk hsel p.property).2.2.1
  have hside := flux_arc_sign hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha
  have hsub (p : Z) (hl : 2*l p < r) (hr : r < l p + τ p π)
      (hx : x = (A p (r-l p,π)).1) :
      let I := {z : Q | z.2 ∈ fluxLevelDomain (a p) (ε p) (l p) (T p) z.1}
      x ∈ (fun z : Q => fluxLevelPoint (A p) (a p) (ε p) (l p) z.1 z.2) '' I := by
    have hπ : π ∈ Ioc (-π) π := ⟨(neg_lt_zero.mpr Real.pi_pos).trans Real.pi_pos,le_rfl⟩
    have hu : ε p * (ε p * π) = π := by rcases (ha.1.1 p).1 with h|h <;> simp [h]
    have ht : τ p π = T p π := he p hπ
    rw [ht] at hr
    refine ⟨(r,a p r (ε p * π)),⟨π,⟨hπ,hl,hr⟩,rfl⟩,?_⟩
    simp only [fluxLevelPoint,OrderIso.symm_apply_apply,hu,hx]
  rcases hp with ⟨hl,_,⟨hu,hr,hx,hn⟩|⟨ht,_,hx,hm,hv,_,hu⟩⟩ <;>
    rcases hq with ⟨hl',_,⟨hv',hr',hx',hn'⟩|⟨ht',_,hx',hm',_,_,hw⟩⟩
  · exact ⟨by
      by_contra hpq
      exact disjoint_left.mp (ha.1.2.2.1 p q hpq) (hsub p hl hr hx) (hsub q hl' hr' hx'),
      hu.trans hv'.symm⟩
  · exact (hn hm').elim
  · exact (hn' hm).elim
  have hne : deriv (τ p) (ε p*u) ≠ 0 := by
    change (if start then 0 < ε p * deriv (τ p) (ε p*u) else ε p * deriv (τ p) (ε p*u) < 0) at hu
    intro hz
    simp [hz] at hu
  have heq : A p (τ p (ε p*u),ε p*u) = A q (τ q (ε q*v),ε q*v) := by
    refine Prod.ext (hx.symm.trans hx') ?_
    by_contra hne'
    have hneg := hside p q _ ht _ ht' (hx.symm.trans hx') hne' (by rw [hx] at hv; exact hv) hne
    cases start
    · exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos
        (le_of_lt (by exact hu)) (le_of_lt (by exact hw)))) hneg
    exact (not_lt_of_ge (mul_nonneg (le_of_lt (by exact hu)) (le_of_lt (by exact hw)))) hneg
  have hi : Y (p,ε p*u) = Y (q,ε q*v) := by
    unfold Y fluxEndpoint
    unfold τ at heq
    rw [he p (Ioo_subset_Ioc_self ht),he q (Ioo_subset_Ioc_self ht')] at heq
    exact heq
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨hin,_,_,_,_⟩,_⟩ := hsel
  have hij := hin (show ((p : E3),ε p*u) ∈ Z ×ˢ Ioc (-π) π from
    ⟨p.property,Ioo_subset_Ioc_self ht⟩) ⟨q.property,Ioo_subset_Ioc_self ht'⟩ hi
  have hpq : p = q := Subtype.ext (congrArg Prod.fst hij)
  subst q
  exact ⟨rfl,mul_left_cancel₀ (by rcases (ha.1.1 p).1 with h|h <;> simp [h]) (congrArg Prod.snd hij)⟩

end RemovableSingularityLean.IntrinsicFlux
