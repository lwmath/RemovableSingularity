/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxSheetHeight
public import RemovableSingularityLean.IntrinsicFlux.FluxHeightConnection
import RemovableSingularityLean.IntrinsicFlux.FluxHeightProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Height and the normal increment at the center

§5. The starting point itself
has a shorter connection in the terminal disk. Keep the square
of the defect for the height and its first power for the normal.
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


variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {Y : Set E3} {ν : E3 → E3} {F : ℝ → E3 → E3 → Prop} {D₁ : E3 → ℝ≥0∞}
    {δ c b : ℝ}

theorem flux_height_center (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hY : FluxTurnEnds S V Y ν (fluxRadius S P d k) F D₁ δ c)
    (hδ : δ ∈ Ioc (0:ℝ) (1/1000000)) (hb : 0 < b)
    {u : ℝ} (hu : u ∈ Ioc (0:ℝ) (1/4)) (hsmall : 24*δ ≤ u)
    {f : E3 → ℝ} (hf : FluxSheetHeight S Y ν (fluxRadius S P d k) F b f)
    {x : E3} (hx : x ∈ Y) :
    let s := fluxRadius S P d k
    let y := fluxShiftPoint F (2*π*s x,x)
    let w := f x • ν x
    let t := (D₁ x).toReal
    let H₀ := fluxCurvatureStar S s u y
    let I := fluxShiftIntegral F s (fun z => E (gapBaseCurvature S z)) x
    ‖ν (x+w) - ν y‖ ≤ 24*s x*t*H₀ ∧
      (E |⟪y-x,ν x⟫| ≤ E (2*π*s x)*I →
        E ‖w‖ ≤ E (32*s x)*I + E (576*(s x)^2*t^2*H₀)) := by
  intro s y w t H₀ I
  obtain ⟨hx',hy,he,hr,_,hD,hpos,_,hdiff⟩ := hY.1 x hx
  have ht : t < δ := (ENNReal.toReal_lt_toReal
    (hD.trans ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top).mpr hD |>.trans_eq
      (ENNReal.toReal_ofReal hδ.1.le)
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have hn := (hν x (flux_turn_ball_half hsel hK hx' hx'.1
    ((intrinsicEDist_self hx'.1).trans_lt
      (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) hr))))).2.self_of_nhdsWithin hx'.1
  obtain ⟨hq,hnear,_⟩ := hf x hx'.1 x hx ((intrinsicEDist_self hx'.1).trans_lt
    (ENNReal.ofReal_pos.mpr (mul_pos hb hr)))
  have hR : 0 ≤ 24*s x*t := mul_nonneg (mul_nonneg (by norm_num) hr.le) ht0
  have hlt : 24*s x*t < u*s y := by
    rw [show s y = s x from he,mul_right_comm]
    exact mul_lt_mul_of_pos_right (by linarith only [ht,hsmall]) hr
  have hd : D S y (x+w) ≤ E (24*s x*t) := by
    refine hnear.trans (ENNReal.ofReal_le_ofReal ?_)
    change 8 * dist x y ≤ 24*s x*t
    rw [dist_comm]
    change dist y x ≤ 3*s x*t at hpos
    linarith only [hpos]
  obtain ⟨h₁,h₂⟩ := flux_height_connection hs hsel hK hν hy hq hu hR hlt hd
  refine ⟨h₁,fun h => flux_height_projection hn.1 hr
    ⟨ht0,by linarith only [ht,hδ.2]⟩ h hdiff ?_ h₂⟩
  have ha := (edist_le_intrinsicEDist _ _ _).trans hd
  rwa [edist_dist,dist_comm,dist_eq_norm,ENNReal.ofReal_le_ofReal_iff hR] at ha

end RemovableSingularityLean.IntrinsicFlux
