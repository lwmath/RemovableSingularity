/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxLevelFiber
public import RemovableSingularityLean.IntrinsicFlux.FluxLevelJoin
public import RemovableSingularityLean.IntrinsicFlux.FluxLevelSign
import RemovableSingularityLean.IntrinsicFlux.FluxTurnOrientation
import RemovableSingularityLean.OneSidedCurvature.MassDistances
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# Oriented continuation at every buffered corner of a regular level

§5. The two terminal labels can belong to
one fan. Their signed stopping-time derivatives have opposite signs.
Use the minimizing side of each arclength parametrization to produce
a continuous level arc with the two prescribed unit tangents.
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

private theorem flux_join_exterior {S P : Set E3} {s : E3 → ℝ} {ν : E3 → E3}
    {d k r : ℝ} {x b c : E3} {γ : ℝ → E3} (hs : embedded_surface S) (hP : P.Finite)
    (hx : x ∈ fluxOmega S P d k) (hg : FluxLevelJoin S ν s r x b c γ) :
    ∀ᶠ u in 𝓝 (0 : ℝ), γ u ∈ fluxOmega S P d k := by
  obtain ⟨h0,hc,_,_,_,_,hh⟩ := hg
  have hm := hh.mono fun _ h => h.1
  have ht : Tendsto γ (𝓝 0) (𝓝[S] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [h0] using hc.tendsto 0,hm⟩
  have hu : ∀ᶠ y in 𝓝[S] x, ∀ p ∈ P,
      E (k * cappedRadius S d p / 20) < intrinsicEDist S p y :=
    (eventually_all_finite hP).mpr fun p hp =>
      (mass_distance_continuous hs p x hx.1).tendsto.eventually (lt_mem_nhds (hx.2 p hp))
  exact hm.and (ht.eventually hu)

theorem flux_level_corners {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G) :
    let s := fluxRadius S P d k
    ∀ᵐ r : ℝ, (∀ p ∈ P, r ≠ 2*(k * cappedRadius S d p / 20)) ∧
      (fluxLevelCorners S V s d r).Finite ∧
      ∀ x ∈ fluxLevelCorners S V s d r,
        ∃ b c : E3, b ≠ c ∧ fluxIncoming S s x = {b,c} ∧
          ∃ γ : ℝ → E3, FluxLevelJoin S ν s r x b c γ ∧
            ∀ᶠ u in 𝓝 (0 : ℝ), γ u ∈ fluxOmega S P d k := by
  intro s
  let Z := fluxContributing S P V d k
  let τ := fun p => fluxClosedStop (T p)
  let y := fun p θ => (A p (τ p θ,θ)).1
  let b := fun p θ => (A p (τ p θ,θ)).2
  choose ε hε hor using fun p : Z =>
    flux_turn_orientation hs hproper ho hd hd' hK hsel p.property hν hG hsmall hGauss
  let m := fun (p : Z) θ => ε p * deriv (τ p) θ
  have hsign := flux_level_sign hs hproper ho hd hd' hk hK hsel hν ε hε hor
  filter_upwards [flux_level_fiber hs hproper ho hd hk hsel] with r h
  obtain ⟨hc,hfin,hf⟩ := h
  refine ⟨hc,hfin,?_⟩
  intro x hx
  obtain ⟨hn,hreg,p,q,θ,hθ,φ,hφ,hp,hq,hne,_⟩ := hf x hx
  have ha (p : Z) (θ) (hθ : θ ∈ Ioc (-π) π) (hp : y p θ = x) :
      b p θ ∈ fluxIncoming S s x ∧ ∃ g, FluxLevelEnd S ν s r (m p θ) x (b p θ) g := by
    obtain ⟨hθ',he,hl,ht,hdt⟩ := hreg p θ hθ hp
    obtain ⟨_,_,_,_,_,_,_,hh⟩ := flux_turn_lipschitz hs hproper ho hd hk hsel p.property
    obtain ⟨a,_,_,ha⟩ := flux_level_end hs hproper ho hd hk hsel p.property (ν := ν)
      (hε p) hθ' (fun z hz => ⟨(hor p z hz).2.1,(hor p z hz).2.2.2⟩) hl he ht hdt
    rw [← hp] at hn ⊢
    exact ⟨(hh θ hθ' hn).2.2.2.2.2.1,_,ha⟩
  obtain ⟨hb,g,hg⟩ := ha p θ hθ hp
  obtain ⟨hb',g',hg'⟩ := ha q φ hφ hq
  have hi : fluxIncoming S s x = {b p θ,b q φ} := by
    refine Subset.antisymm (fun v hv => ?_) (insert_subset hb (singleton_subset_iff.mpr hb'))
    by_contra hv'
    simp only [mem_insert_iff,mem_singleton_iff,not_or] at hv'
    exact hn ⟨b p θ,hb,b q φ,hb',v,hv,hne,Ne.symm hv'.1,Ne.symm hv'.2⟩
  obtain ⟨hθ',_,_,_,hdθ⟩ := hreg p θ hθ hp
  have hφ' := (hreg q φ hφ hq).1
  have hm : m p θ * m q φ < 0 := hsign p q θ hθ' φ hφ' (hp.trans hq.symm) hne
    (show ¬ fluxVertex S s (y p θ) from (show y p θ = x from hp).symm ▸ hn) hdθ
  have hxΩ : x ∈ fluxOmega S P d k := by
    have hsel₀ := hsel
    obtain ⟨_,hPK,_,hsep,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
    obtain ⟨_,_,δ,hδ,_,_,_,hA,h0,_⟩ := (hfan p p.property).1
    have hu := (flux_turn_continuous hs hproper ho hd hk
      hsel₀ p.property).2.2.2 θ (Ioc_subset_Icc_self hθ)
    have hlev := hreg p θ hθ hp
    apply flux_image_exterior hs (hPK.trans inter_subset_left) p.property.1 hd hk hsep hδ hA
      (fun t => congrArg Prod.fst (h0 t))
    refine ⟨(τ p θ,θ),⟨⟨⟨?_,hu.1.2⟩,hθ⟩,hu.2.2.1⟩,hp⟩
    have he := hlev.2.1
    have hl := hlev.2.2.1
    dsimp only [τ]
    linarith only [he,hl]
  have hP := hsel.1
  rcases mul_neg_iff.mp hm with h|h
  · have hj := flux_level_join h.2 h.1 hg' hg
    exact ⟨_,_,hne.symm,hi.trans (pair_comm _ _),_,hj,flux_join_exterior hs hP hxΩ hj⟩
  have hj := flux_level_join h.1 h.2 hg hg'
  exact ⟨_,_,hne,hi,_,hj,flux_join_exterior hs hP hxΩ hj⟩

end RemovableSingularityLean.IntrinsicFlux
