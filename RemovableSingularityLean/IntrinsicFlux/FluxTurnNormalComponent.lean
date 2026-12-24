/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnNormalDistance
public import RemovableSingularityLean.IntrinsicFlux.FluxCircleReach
import RemovableSingularityLean.IntrinsicFlux.FluxArcClosed
import RemovableSingularityLean.IntrinsicFlux.FluxArcVariation
import RemovableSingularityLean.IntrinsicFlux.FluxWalkVariation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Displacement in the initial normal direction

§5. On each arc the velocity is perpendicular to the
current normal. Its component in the initial normal direction is
bounded by the change of normal up to that time. The curvature
integral controls all these changes, including on repeated arcs.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric MeasureTheory Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria
open scoped ENNReal NNReal Real RealInnerProductSpace

local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ

variable {S V K P : Set E3} {d k H : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}
    {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}
    {B : Set ℝ} {x y : E3}

private theorem flux_arc_normal_component (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g) (r : ℝ) (n : E3) :
    FluxArcBound L g (fun z => ⟪z,n⟫) (fun z => E ‖ν z - n‖) r := by
  intro i hl u v hu huv hv
  let γ := fun t => g i (r,t)
  have hc : LipschitzOnWith 1 γ (Icc 0 (L i r)) := (flux_arc_closed hsel ha r i hl).2.1
  have hf : LipschitzOnWith ‖n‖₊ (fun t => ⟪γ t,n⟫) (Icc 0 (L i r)) := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
    have h := hc.dist_le_mul z hz w hw
    rw [NNReal.coe_one,one_mul,dist_eq_norm] at h
    rw [Real.dist_eq,← inner_sub_left,mul_comm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  refine flux_arc_variation huv (hf.mono (Icc_subset_Icc hu hv)) ?_
  refine Eventually.of_forall fun t ht => ?_
  have h : t ∈ Ioo 0 (L i r) := Ioo_subset_Ioo hu hv ht
  obtain ⟨_,_,_,_,_,hd,hn⟩ := (((ha.2 i.1).2 r).2.2.1 i.2).2.2 t h
  let w := tubeCross (ν (γ t)) (fluxDirection S (fluxRadius S P d k) (γ t))
  have ho : ⟪w,ν (γ t)⟫ = 0 := by
    simp [w,EuclideanSpace.inner_eq_star_dotProduct,tubeCross]
  have he : deriv (fun z => ⟪γ z,n⟫) t = ⟪w,n - ν (γ t)⟫ := by
    rw [inner_sub_right,ho,sub_zero]
    simpa only [inner_zero_right,zero_add] using (hd.inner ℝ (hasDerivAt_const t n)).deriv
  rw [he]
  refine ENNReal.ofReal_le_ofReal ((abs_real_inner_le_norm _ _).trans ?_)
  rw [show ‖w‖ = 1 from hn,one_mul,norm_sub_rev]

theorem flux_reach_normal_component (hs : embedded_surface S)
    (hd' : d ≤ 1/8) (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g) (hb : FluxShiftLevels L g B)
    {t : ℝ} (hxy : FluxCircleReach L g B t x y) :
    let F := FluxShiftRel L g B
    let s := fluxRadius S P d k
    E |⟪y-x,ν x⟫| ≤ E t * ∫⁻ u in Ioc 0 t,
      fluxShiftPull F s (fun _ => u) (fun z => E (gapBaseCurvature S z)) x := by
  intro F s
  let h := fun u => fluxShiftPull F s (fun _ => u) (fun z => E (gapBaseCurvature S z)) x
  let W := fun a => ∫⁻ u in Ioc 0 a, h u
  refine le_trans (b := ∫⁻ a in Ioc 0 t, W a) ?_ ?_
  · obtain ⟨ht,r,hr,p,i,j,u,v,hi,hj,hc,hl,hu,hv,he,hx,hy⟩ := hxy
    rw [inner_sub_left]
    have hjoin (i j) (hij : FluxArcNext L g r i j) :
        ⟪g i (r,L i r),ν x⟫ = ⟪g j (r,0),ν x⟫ := by rw [hij.2.2]
    have hwalk := flux_walk_variation (f := fun i z => ⟪g i (r,z),ν x⟫)
      (w := fun i z => E ‖ν (g i (r,z)) - ν x‖) (H := W)
      (flux_arc_normal_component hsel ha r (ν x))
      (fun a ha' q k z hq => flux_turn_normal_distance hs hd' hK hν hsel ha hb
        (x := x) (y := g k (r,z)) (t := a) ⟨ha',r,hr,q,i,k,u,z,hq,hx,rfl⟩)
      hjoin ht hi hj hc hl hu hv he
    rwa [hx,hy] at hwalk
  refine le_trans (b := ∫⁻ _ in Ioc 0 t, W t)
    (setLIntegral_mono' measurableSet_Ioc fun a ha =>
      lintegral_mono_set (Ioc_subset_Ioc_right ha.2)) ?_
  rw [setLIntegral_const,Real.volume_Ioc,sub_zero,mul_comm]

theorem flux_turn_normal_component (hs : embedded_surface S)
    (hd' : d ≤ 1/8) (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g) (hb : FluxShiftLevels L g B)
    (hxy : FluxShiftRel L g B (2*π*fluxRadius S P d k x) x y) :
    let F := FluxShiftRel L g B
    let s := fluxRadius S P d k
    E |⟪y-x,ν x⟫| ≤ E (2*π*s x) * fluxShiftIntegral F s (fun z => E (gapBaseCurvature S z)) x := by
  obtain ⟨ht,r,hr,p,i,j,u,v,⟨hi,hj,hc,hl,hu,hv,he⟩,hx,hy⟩ := hxy
  exact flux_reach_normal_component hs hd' hK hν hsel ha hb
    (t := 2*π*fluxRadius S P d k x)
    ⟨ht,r,hr,p,i,j,u,v,hi,hj,hc,hl,hu,Ioo_subset_Ioc_self hv,he,hx,hy⟩

end RemovableSingularityLean.IntrinsicFlux
