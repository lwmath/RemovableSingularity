/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxDirectionSegments
import RemovableSingularityLean.IntrinsicFlux.FluxDirectionBridge
import RemovableSingularityLean.IntrinsicFlux.FluxDirectionLength
import RemovableSingularityLean.IntrinsicFlux.FluxDirectionChord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Nearby radial directions on retained rays

§5. Compare the forward point on the first ray
with a point behind the neighbor on its own ray. The radius
difference almost realizes the total length, forcing the velocities
to be close. No graph coordinates or distributional Hessians enter.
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
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

theorem flux_direction_compare (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {δ b : ℝ} (hδ : 0 < δ) (hb : b ∈ Ioc (0:ℝ) (1/32)) (hsmall : 184*b < δ^2)
    {x : E3} (hx : x ∈ fluxRetained S P V d k A T) (hm : closedBall x (6*d) ⊆ V) :
    let s := fluxRadius S P d k
    let e := fluxDirection S s
    x ∉ fluxInterface S s ∧ ‖e x‖ = 1 ∧
      ∀ y ∈ S, D S x y ≤ E (b^2*s x) → y ∉ fluxInterface S s →
        ‖e y - e x‖ < δ := by
  intro s e
  have hxV : x ∈ S ∩ V := ⟨hx.2.1,hm (mem_closedBall_self (by positivity))⟩
  have hr : 0 < s x := lt_of_lt_of_le
    (div_pos (mul_pos hk (cappedRadius_pos hs hd hxV.1)) (by norm_num))
    (hsel.2.2.2.2.2.2.1 _ hxV).2.1
  let u := b*s x
  have hu : 0 < u := mul_pos hb.1 hr
  have hb' : b ≤ 1 := by linarith only [hb.2]
  have hur : 3*u ≤ s x / 4 := by
    unfold u
    linarith only [mul_le_mul_of_nonneg_right hb.2 hr.le,hr]
  obtain ⟨hn,hv,p,hp,hxp,hep,h₁⟩ :=
    flux_direction_forward hs hd hk hsel hxV hx.1 hu rfl hur
  refine ⟨hn,hv,?_⟩
  intro y hy hxy hn'
  rw [sq,mul_assoc] at hxy
  change D S x y ≤ E (b*u) at hxy
  have hxy' := hxy.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hu.le hb'))
  have hdist : D S x y ≤ E (s x/4) :=
    hxy'.trans (ENNReal.ofReal_le_ofReal (by linarith only [hu,hur]))
  have hyV := flux_direction_inside hd hsel hxV.1 hm hy hdist
  obtain ⟨a,ha,z,hz,hz'⟩ := flux_direction_neighbor hd hk hsel hx hy hm hdist
  obtain ⟨hw,q,hq,hyq,heq,h₂⟩ :=
    flux_direction_backward hs hd hk hsel hxV hyV hr hu rfl hur hxy' hn' ha hz hz'
  obtain ⟨hpV,t,ht,he,ht'⟩ := flux_direction_length hd hsel hxV hyV hm hp hq hu
    ⟨hb.1,hb'⟩ hur hxy hxp hyq hep heq
  have hch := flux_direction_bridge hs hsel hpV hq hr hu rfl hur hep ht he
  have hdist' := (edist_le_intrinsicEDist _ _ _).trans hxy
  rw [edist_dist,ENNReal.ofReal_le_ofReal_iff (mul_pos hb.1 hu).le] at hdist'
  rw [norm_sub_rev]
  exact flux_direction_chord hu hδ hsmall hv hw hdist' h₁ h₂ ht' hch

theorem flux_nearby_directions (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) :
    let s := fluxRadius S P d k
    let e := fluxDirection S s
    let c := (min (min a (1/32)) (δ^2/185))^2
    c ∈ Ioc (0:ℝ) a ∧ ∀ x ∈ fluxRetained S P V d k A T, closedBall x (6*d) ⊆ V →
      x ∉ fluxInterface S s ∧ ‖e x‖ = 1 ∧
        ∀ y ∈ S, D S x y ≤ E (c*s x) → y ∉ fluxInterface S s → ‖e y - e x‖ < δ := by
  intro s e c
  let b := min (min a (1/32)) (δ^2/185)
  have hb : 0 < b := by unfold b; positivity
  have h₁ : b ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : b ≤ 1/32 := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : b ≤ δ^2/185 := min_le_right _ _
  change b^2 ∈ Ioc (0:ℝ) a ∧ _
  refine ⟨⟨by positivity,by nlinarith only [h₁,h₂,hb]⟩,fun _ hx hm =>
    flux_direction_compare hs hd hk hsel hδ ⟨hb,h₂⟩ (by linarith only [hb,h₃]) hx hm⟩

end RemovableSingularityLean.IntrinsicFlux
