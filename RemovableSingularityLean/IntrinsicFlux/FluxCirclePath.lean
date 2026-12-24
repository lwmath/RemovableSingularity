/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCircleMatch
public import RemovableSingularityLean.IntrinsicFlux.FluxCircleWalk
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnDefect
import Mathlib.Tactic.Positivity

/-!
# Comparison along a finite list of consecutive arcs

§5. Predict the same terminal time along every
piece. At that time the prediction is the actual position.
A terminal point may itself be a crossing.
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

private theorem flux_circle_cost {ι : Type} (L : ι → ℝ) (R : ι → ι → Prop) (t : ℝ)
    (w : ι → ℝ≥0∞) (i : ι) (x : ℝ) (c : ℝ≥0∞) :
    fluxShiftCost L R t (fun j => c * w j) i x = c * fluxShiftCost L R t w i x := by
  unfold fluxShiftCost
  simp only [← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => tsum_congr fun p => ?_
  exact indicator_const_mul _ (fun _ => w j) c x

theorem flux_circle_path {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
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
    {B : Set ℝ} (hb : FluxShiftLevels L g B)
    {J : E3 → ℝ≥0∞}
    (hJ : ∀ i r x, x ∈ Ioo 0 (L i r) → J (g i (r,x)) =
      fluxShiftCost (fun j => L j r) (FluxArcNext L g r) (2*π*r) (fluxHitJump A T ε b c L g r) i x) :
    let Z := fluxContributing S P V d k
    let s := fluxRadius S P d k
    let F := FluxShiftRel L g B
    let e := fluxDirection S s
    let D₀ := fluxTurnDefect S s F J
    ∀ᵐ r : ℝ, r ∈ B → ∀ i j : ↥Z × ℕ, ∀ u v t : ℝ, ∀ p : List (↥Z × ℕ),
      p.head? = some i → p.getLast? = some j → p.IsChain (FluxArcNext L g r) →
      (∀ k ∈ p, 0 < L k r) → u ∈ Ioo 0 (L i r) → v ∈ Ioc 0 (L j r) →
      u + t = ((p.map fun k => L k r).sum - L j r) + v →
      t ∈ Icc 0 (2*π*r) →
      let X := g i (r,u)
      D₀ X < 1 → E ‖g j (r,v) - fluxCircle r t X (e X) (tubeCross (ν X) (e X))‖ ≤
        E (3*r) * D₀ X := by
  intro Z s F e D₀
  let Y := fluxCirclePrediction S d k A ν ε a b g
  let w := fluxHitJump A T ε b c L g
  have hm := (flux_shift_maps hsel ha hb).1
  filter_upwards [flux_circle_match hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha]
    with r hmatch
  intro hr i j u v t p hi hj hc hl hu hv he ht X hD
  let h := fluxTurnRate S s
  let H₀ := fun z => fluxShiftPull F s (fun _ => z) h X
  have hH (z) (hz : 0 ≤ z) (q k y)
      (hq : FluxShiftWalk (fun m => L m r) (FluxArcNext L g r) z q i k u y) :
      E (3*r) * h (g k (r,y)) ≤ E (3*r) * H₀ z := by
    have hrel : F z X (g k (r,y)) := ⟨hz,r,hr,q,i,k,u,y,hq,rfl,rfl⟩
    obtain ⟨hd',heq⟩ := (hm.2.2.1 _ _ _).mp hrel
    unfold H₀ fluxShiftPull
    rw [indicator_of_mem hd',Function.comp_apply,heq]
  have hw := flux_circle_walk (T := t) (f := Y r) (w := fun k y => E (3*r) * h (g k (r,y)))
    (H := fun z => E (3*r) * H₀ z) (W := fun k => E (3*r) * w r k)
    (flux_circle_segment hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha r)
    hH hmatch ht.1 hi hj hc hl hu hv he
  obtain ⟨_,_,_,_,_,_,_,harc⟩ :=
    flux_circle_arc hs hproper ho hd hd' hk hK hsel hν ha r i (hu.1.trans hu.2)
  obtain ⟨_,_,_,hxu,hdir,_⟩ := harc u hu
  have hrad : s X = r := hxu
  have hy : Y r i u t = fluxCircle r t X (e X) (tubeCross (ν X) (e X)) := by
    unfold e X s
    rw [hdir]
    rfl
  have hy' : Y r j v 0 = g j (r,v) := by simp [Y,fluxCirclePrediction,fluxCircle]
  rw [sub_self,hy',hy,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    flux_circle_cost,← mul_add] at hw
  refine hw.trans (mul_le_mul_right ?_ _)
  have heq : D₀ X = fluxShiftIntegral F s h X + J X :=
    min_eq_right (lt_of_not_ge (fun h => hD.ne (min_eq_left h))).le
  rw [heq,fluxShiftIntegral,hrad,show J X = _ from hJ i r u hu]
  exact add_le_add (lintegral_mono_set (Ioc_subset_Ioc_right ht.2))
    (flux_hit_monotone ht.2 _ _ _)

end RemovableSingularityLean.IntrinsicFlux
