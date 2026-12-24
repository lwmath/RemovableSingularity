/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxEndpointSurj
public import RemovableSingularityLean.IntrinsicFlux.FluxEndpointInj
public import RemovableSingularityLean.IntrinsicFlux.FluxInterfaceProfiles
import Mathlib.Tactic.Positivity

/-!
# Multiplicity of a terminal point

§5. Index arrivals by the center and the angle together.
The terminal velocity is a bijection from each fiber to the incoming
directions. In particular a nonvertex tie has precisely two parameters,
including when they start at the same center.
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

open Metric

/-- Terminal state of the selected ray indexed by center and angle. -/
@[expose] noncomputable def fluxEndpoint (A : E3 → Q → E3 × E3) (T : E3 → ℝ → ℝ)
    (q : E3 × ℝ) : E3 × E3 := A q.1 (T q.1 q.2,q.2)

theorem flux_endpoint_fiber {S P U V : Set E3} {k d : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hPS : P ⊆ S) (hd : 0 < d) (hk : 0 < k)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q) :
    let s := fluxRadius S P d k
    let Z := fluxContributing S P V d k
    (∀ p ∈ Z, ∃ (a b : E3) (δ : ℝ), 0 < δ ∧ ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a,b⟫ = 0 ∧
      MassFlowOn S (A p) (Ioo (-δ) (2*d)) ∧ (∀ θ, A p (0,θ) = (p,rayDirection a b θ)) ∧
      InjOn (rayDirection a b) (Ioc (-π) π)) →
    (∀ p ∈ Z, let l := k * R S d p / 20
      ∀ θ ∈ Ioc (-π) π, T p θ ∈ Ico (2*l) (2*d) ∧
        (∀ t ∈ Ico 0 (2*d), s (A p (t,θ)).1 = l + t ↔ t ≤ T p θ) ∧
        ∀ t ∈ Ioo 0 (T p θ), (A p (t,θ)).1 ∉ fluxInterface S s) →
    let F := fluxEndpoint A T
    let J := Z ×ˢ Ioc (-π) π
    InjOn F J ∧ (∀ q ∈ J, (F q).2 ∈ fluxIncoming S s (F q).1) ∧
    ∀ x ∈ fluxInterface S s, closedBall x (13/4*d) ⊆ V →
      (∀ w ∈ fluxIncoming S s x, ∃ p ∈ P, ∃ u : E3 → ℝ, fluxArrival S d k p u x ∧
        s x = u x ∧ gapBaseGradient S u x = w) →
      let B := {q ∈ J | (F q).1 = x}
      BijOn (fun q => (F q).2) B (fluxIncoming S s x) ∧
      (¬ fluxVertex S s x → ∃ q r, q ≠ r ∧ B = {q,r}) := by
  intro s Z hfan hstop F J
  have hZ : Z ⊆ P := fun _ h => h.1
  have he (p) (hp : p ∈ Z) (θ) (hθ : θ ∈ Ioc (-π) π) :
      s (A p (T p θ,θ)).1 = k * R S d p / 20 + T p θ := by
    obtain ⟨ht,hiff,_⟩ := hstop p hp θ hθ
    have hl := mul_pos hk (cappedRadius_pos hs hd (hPS (hZ hp)))
    exact (hiff _ ⟨(by positivity : 0 ≤ 2*(k * R S d p / 20)).trans ht.1,ht.2⟩).mpr le_rfl
  have hi : InjOn F J := flux_endpoint_inj (T := T) hs hp ho hPS hZ hd hk hsep hfan
    (fun p h θ hθ => ⟨(hstop p h θ hθ).1,he p h θ hθ⟩)
  have hv : ∀ q ∈ J, (F q).2 ∈ fluxIncoming S s (F q).1 := by
    rintro ⟨p,θ⟩ ⟨h,hθ⟩
    obtain ⟨_,_,_,hδ,_,_,_,hA,h0,_⟩ := hfan p h
    exact (flux_endpoint_prefix (θ := θ) hs hPS (hZ h) hd hk hδ hA (congrArg Prod.fst (h0 θ))
      (hstop p h θ hθ).1 (he p h θ hθ)).2.2.1
  refine ⟨hi,hv,?_⟩
  intro x hx hm harr B
  have hb : BijOn (fun q => (F q).2) B (fluxIncoming S s x) := by
    refine ⟨fun q h => h.2 ▸ hv q h.1,?_,?_⟩
    · intro q h r hr eq
      exact hi h.1 hr.1 (Prod.ext (h.2.trans hr.2.symm) eq)
    intro w hw
    obtain ⟨p,h,θ,hθ,hx'⟩ := flux_endpoint_surj (A := A) (T := T) hs hp ho hPS hd hk hm hx
      (harr w hw) hfan (fun p h θ hθ => (hstop p h θ hθ).2)
    exact ⟨(p,θ),⟨⟨h,hθ⟩,congrArg Prod.fst hx'⟩,congrArg Prod.snd hx'⟩
  refine ⟨hb,?_⟩
  intro hn
  obtain ⟨u,hu,v,hv',hne⟩ := Set.not_subsingleton_iff.mp hx.2
  obtain ⟨q,hq,rfl⟩ := hb.surjOn hu
  obtain ⟨r,hr,rfl⟩ := hb.surjOn hv'
  refine ⟨q,r,fun h => hne (congrArg (fun z => (F z).2) h),Subset.antisymm ?_ ?_⟩
  · intro y hy
    by_cases h : (F q).2 = (F y).2
    · exact Or.inl (hb.injOn hq hy h).symm
    by_cases h' : (F r).2 = (F y).2
    · exact Or.inr (hb.injOn hr hy h').symm
    exact (hn ⟨_,hu,_,hv',_,hb.mapsTo hy,hne,h,h'⟩).elim
  rintro y (rfl | hy)
  · exact hq
  exact (mem_singleton_iff.mp hy).symm ▸ hr

end RemovableSingularityLean.IntrinsicFlux
