/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCircleReach
import RemovableSingularityLean.IntrinsicFlux.FluxCirclePrefix
import RemovableSingularityLean.IntrinsicFlux.FluxNormalTurn
import Mathlib.Tactic.Positivity

/-!
# Circular approximation up to and including one turn

§5. At almost every starting point in the test
support the estimate holds simultaneously at all times. Include
terminal hits in the arc relation. After one turn the reference
circle returns to the starting point.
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

theorem flux_turn_circle {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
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
    {B : Set ℝ} (hb : FluxShiftAvailable V d L g B)
    {J : E3 → ℝ≥0∞}
    (hJ : ∀ i r x, x ∈ Ioo 0 (L i r) → J (g i (r,x)) =
      fluxShiftCost (fun j => L j r) (FluxArcNext L g r) (2*π*r) (fluxHitJump A T ε b c L g r) i x)
    {f : E3 → ℝ} (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) :
    let s := fluxRadius S P d k
    let F := FluxShiftRel L g B
    let e := fluxDirection S s
    let D₀ := fluxTurnDefect S s F J
    ∀ᵐ x ∂(surfaceMeasure E3).restrict (fluxOmega S P d k),
      x ∈ closure {y ∈ S | f y ≠ 0} →
      let l := 2*π*s x
      let y := fluxShiftPoint F (l,x)
      0 < s x ∧ F l x y ∧
        (D₀ x < 1 → dist y x ≤ 3*s x * (D₀ x).toReal ∧
          ∀ t ∈ Icc 0 l, (∃ z, FluxCircleReach L g B t x z) ∧
            ∀ z, FluxCircleReach L g B t x z →
              dist z (fluxCircle (s x) t x (e x) (tubeCross (ν x) (e x))) ≤
                3*s x * (D₀ x).toReal) := by
  intro s F e D₀
  obtain ⟨_,_,_,_,_,_,hfull⟩ := flux_normal_turn hs hd' hK hν hsel ha hb hd hf
  have hh := flux_circle_reach hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha hb.1 hJ hf
  filter_upwards [hfull,hh] with x hx h hsup
  intro l y
  obtain ⟨hpos,hxy,_⟩ := hx hsup
  have hr : 0 < s x := pos_of_mul_pos_right hpos (by positivity)
  refine ⟨hr,hxy,?_⟩
  intro hD
  have he (t) (ht : t ≤ l) (z) (hz : FluxCircleReach L g B t x z) :
      dist z (fluxCircle (s x) t x (e x) (tubeCross (ν x) (e x))) ≤
        3*s x * (D₀ x).toReal := by
    have hc := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (hD.trans ENNReal.one_lt_top).ne) (h hsup hD t ht z hz)
    rw [ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 3*s x)] at hc
    exact (dist_eq_norm _ _).trans_le hc
  change F l x y at hxy
  obtain ⟨hl,r,hr',p,i,j,u,v,hp,hu,hv⟩ := hxy
  have hreach : FluxCircleReach L g B l x y := by
    obtain ⟨hi,hj,hc,hlen,hx',hy',ht⟩ := hp
    exact ⟨hl,r,hr',p,i,j,u,v,hi,hj,hc,hlen,hx',Ioo_subset_Ioc_self hy',ht,hu,hv⟩
  constructor
  · have hy := he l le_rfl y hreach
    unfold l at hy
    rwa [flux_circle_return _ _ _ hr] at hy
  intro t ht
  obtain ⟨q,m,z,hi,hj,hc,hlen,hz,heq⟩ := flux_circle_prefix hp ht
  exact ⟨⟨g m (r,z),ht.1,r,hr',q,i,m,u,z,hi,hj,hc,hlen,hp.2.2.2.2.1,hz,heq,hu,rfl⟩,
    he t ht.2⟩

end RemovableSingularityLean.IntrinsicFlux
