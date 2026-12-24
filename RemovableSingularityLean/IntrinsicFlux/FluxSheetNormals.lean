/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxSheetHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Normals of the corresponding sheets

§5. Compare the normals first on the base, then
at the two centers, and finally on the terminal sheet. The
resulting positive cosine supplies transversality for the
implicit equation of the signed height.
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

theorem flux_sheet_normals (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hY : FluxTurnEnds S V Y ν (fluxRadius S P d k) F D₁ δ c)
    (hδ : δ ∈ Ioc (0:ℝ) (1/1000000)) (hb : b ∈ Ioc (0:ℝ) (1/8)) (hsmall : 3*b ≤ δ)
    {f : E3 → ℝ} (hf : FluxSheetHeight S Y ν (fluxRadius S P d k) F b f)
    {x p : E3} (hx : x ∈ Y) (hp : p ∈ S)
    (hd : D S x p < E (b * fluxRadius S P d k x)) :
    let r := fluxRadius S P d k x
    let y := fluxShiftPoint F (2*π*r,x)
    let q := p + f p • ν p
    p ∈ S ∩ closedBall (0 : E3) (1/2) ∧ q ∈ S ∩ closedBall (0 : E3) (1/2) ∧
      ‖ν p‖ = 1 ∧ ‖ν q‖ = 1 ∧ ‖ν p - ν q‖ ≤ 133*δ ∧ 1/2 ≤ ⟪ν q,ν p⟫ ∧
      |f p| ≤ 36*δ*r ∧ D S y q ≤ E (32*δ*r) := by
  intro r y q
  obtain ⟨hx',hy,he,hr,_⟩ := hY.1 x hx
  obtain ⟨hxp,hpy,hxy⟩ := flux_base_close hY hδ hb hsmall hx hd
  obtain ⟨hq,hq',hf'⟩ := hf p hp x hx hd
  have hr' : 0 < r := hr
  have hδ' := hδ.1
  change dist p y ≤ 4*δ*r at hpy
  have hq₁ : D S y q ≤ E (32*δ*r) :=
    hq'.trans (ENNReal.ofReal_le_ofReal (by change 8*dist p y ≤ _; linarith only [hpy]))
  have hp₁ := flux_turn_ball_half hsel hK hx' hp (hd.trans_le
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith only [hb.2]) hr.le)))
  have hq₃ : q ∈ S ∩ closedBall (0:E3) (1/2) := by
    refine flux_turn_ball_half hsel hK hy hq (hq₁.trans_lt ?_)
    rw [he]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 1/4*r)).mpr
    linarith only [mul_le_mul_of_nonneg_right hδ.2 hr'.le,hr']
  obtain ⟨_,hnp,h₁⟩ := flux_start_normal hs hsel hK hν hx' hp hr rfl
    ⟨hδ.1,by linarith only [hδ.2]⟩ hxp
  obtain ⟨_,hnq,h₂⟩ := flux_start_normal hs hsel hK hν hy hq hr he
    (show 32*δ ∈ Ioc (0:ℝ) (1/8) from ⟨by positivity,by linarith only [hδ.2]⟩) hq₁
  have h₃ : ‖ν p - ν q‖ ≤ 133*δ := by
    rw [norm_sub_rev] at h₁
    refine (norm_sub_le_norm_sub_add_norm_sub _ (ν x) _).trans ?_
    have h₄ := norm_sub_le_norm_sub_add_norm_sub (ν x) (ν y) (ν q)
    change ‖ν y - ν q‖ ≤ 4*(32*δ) at h₂
    change ‖ν x - ν y‖ ≤ δ at hxy
    linarith only [h₁,h₂,hxy,h₄]
  refine ⟨hp₁,hq₃,hnp,hnq,h₃,?_,hf'.trans ?_,hq₁⟩
  · have h₄ : ‖ν p - ν q‖ ≤ 1 := by linarith only [h₃,hδ.2]
    have h₅ := pow_le_pow_left₀ (norm_nonneg _) h₄ 2
    rw [norm_sub_sq_real,hnp,hnq,real_inner_comm (ν q)] at h₅
    linarith only [h₅]
  · change 9*dist p y ≤ _
    linarith only [hpy]

end RemovableSingularityLean.IntrinsicFlux
