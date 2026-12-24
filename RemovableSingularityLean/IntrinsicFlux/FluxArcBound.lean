/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArcClosed
public import RemovableSingularityLean.IntrinsicFlux.FluxArcDifferentiable
public import RemovableSingularityLean.IntrinsicFlux.FluxArcTest
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftAvailable

/-!
# Test variation on every subarc at almost every level

§5. Intersect the regular levels with a measurable
set of full measure on which the Lipschitz test admits the gradient
bound on all closed subarcs. This leaves both travel properties intact.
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

/-- Variation of the test along each oriented arc, endpoints included. -/
@[expose] def FluxArcBound {ι : Type} (L : ι → ℝ → ℝ) (g : ι → Q → E3)
    (f : E3 → ℝ) (w : E3 → ℝ≥0∞) (r : ℝ) : Prop :=
  ∀ i, 0 < L i r → ∀ u v, 0 ≤ u → u ≤ v → v ≤ L i r →
    E |f (g i (r,v)) - f (g i (r,u))| ≤ ∫⁻ z in Ioc u v, w (g i (r,z))

theorem flux_arc_bound {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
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
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {f : E3 → ℝ} (hf : ∃ M, LipschitzOnWith M f S) :
    ∃ B, FluxShiftAvailable V d L g B ∧
      ∀ r ∈ B, FluxArcBound L g f (fun x => E ‖gapBaseGradient S f x‖) r := by
  obtain ⟨B,hB,htravel⟩ := flux_shift_available hs hproper ho hd hd' hk hK hsel hν
    hG hsmall hGauss ha
  have ha' := flux_arc_differentiable hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss
    ha (f := f) (fun _ _ => ⟨_,S,self_mem_nhdsWithin,hf.choose_spec⟩)
  obtain ⟨N,hN,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp ha')
  have hn : ∀ᵐ r : ℝ, r ∉ N := ae_iff.mpr (by simpa using hz)
  refine ⟨B \ N,⟨⟨hB.1.diff hm,hB.2.1.and hn,fun r h => hB.2.2 r h.1⟩,?_⟩,?_⟩
  · intro r hr i u hu t ht hb he
    obtain ⟨⟨y,ht',q,hq,p,m,j,x,z,hp,hx,hy⟩,⟨y',ht'',q',hq',p',m',j',x',z',hp',hx',hy'⟩⟩ :=
      htravel r hr.1 i u hu t ht hb he
    have hr' := (((ha.2 i.1).2 r).2.2.1 i.2).2.2 u hu
    have hq₁ := (((ha.2 m.1).2 q).2.2.1 m.2).2.2 x hp.2.2.2.2.1
    have hq₂ := (((ha.2 j'.1).2 q').2.2.1 j'.2).2.2 z' hp'.2.2.2.2.2.1
    have eq : q = r := hq₁.2.2.2.1.symm.trans
      ((congrArg (fluxRadius S P d k) hx).trans hr'.2.2.2.1)
    have eq' : q' = r := hq₂.2.2.2.1.symm.trans
      ((congrArg (fluxRadius S P d k) hy').trans hr'.2.2.2.1)
    subst q q'
    exact ⟨⟨y,ht',r,hr,p,m,j,x,z,hp,hx,hy⟩,⟨y',ht'',r,hr,p',m',j',x',z',hp',hx',hy'⟩⟩
  intro r hr i hl u v hu huv hv
  obtain ⟨hg,hlip,hder⟩ := flux_arc_closed hsel ha r i hl
  refine flux_arc_test hs hl hf hg hlip hder ?_ hu huv hv
  by_contra hn'
  exact hr.2 (hN fun h => hn' (h i))

end RemovableSingularityLean.IntrinsicFlux
