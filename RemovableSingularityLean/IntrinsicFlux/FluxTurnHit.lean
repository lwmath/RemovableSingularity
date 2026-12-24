/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnCosine
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnDomain
import RemovableSingularityLean.IntrinsicFlux.FluxNormalLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The intersection on one terminal sheet

§5. Project along the base normal on an intrinsic
ball at the return point. Keep the actual distance to the return
point in the estimates, including the case of zero displacement.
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

/-- A signed displacement reaching the specified sheet. -/
@[expose] def FluxLands (S : Set E3) (ν : E3 → E3) (y p : E3) (r t : ℝ) : Prop :=
  p + t • ν p ∈ S ∧ D S y (p + t • ν p) < E ((1/512*r)/4)

theorem flux_turn_hit (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hY : FluxTurnEnds S V Y ν (fluxRadius S P d k) F D₁ δ c)
    (hδ : δ ∈ Ioc (0:ℝ) (1/1000000)) (hb : b ∈ Ioc (0:ℝ) (1/8)) (hsmall : 3*b ≤ δ)
    {x p : E3} (hx : x ∈ Y) (hp : p ∈ S)
    (hd : D S x p < E (b * fluxRadius S P d k x)) :
    let r := fluxRadius S P d k x
    let y := fluxShiftPoint F (2*π*r,x)
    (∃ t : ℝ, p + t • ν p ∈ S ∧ D S y (p+t • ν p) ≤ E (8*dist p y) ∧ |t| ≤ 9*dist p y) ∧
      ∀ t u, FluxLands S ν y p r t → FluxLands S ν y p r u → t = u := by
  intro r y
  obtain ⟨hx',hy,he,hr,_⟩ := hY.1 x hx
  obtain ⟨hxp,hpy,hxy⟩ := flux_base_close hY hδ hb hsmall hx hd
  obtain ⟨_,hn,hνp⟩ := flux_start_normal hs hsel hK hν hx' hp hr rfl
    ⟨hδ.1,by linarith only [hδ.2]⟩ hxp
  have hn' : ‖ν p - ν y‖ ≤ 1/128 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (ν x) _).trans ?_
    rw [norm_sub_rev (ν p)]
    linarith only [hνp,hxy,hδ.2]
  have hcos := flux_turn_cosine hs hsel hK hν hy hn hn' hr he
  obtain ⟨_,_,_,_,_,_,_,_,_,hrad,_⟩ := hsel
  obtain ⟨_,_,_,hk,hS,_⟩ := (hrad (1/512)
    ⟨by norm_num,by norm_num⟩).2 y hy
  dsimp only at hk hS
  change fluxRadius S P d k y = r at he
  rw [he] at hk hS
  have hr' : 0 < r := hr
  have hpy' : dist p y < (1/512*r)/4 := by
    change dist p y ≤ 4*δ*r at hpy
    linarith only [hpy,mul_le_mul_of_nonneg_right hδ.2 hr'.le,hr']
  obtain ⟨hit,huniq⟩ := flux_normal_line hs hy.1 hn (by positivity : 0 < 1/512*r)
    hk (fun _ hz => (hS hz).1) (fun _ hz h => subset_closure ⟨hz,h⟩) hcos hpy'
  exact ⟨hit,fun t u ht hu => huniq t u ht.1 hu.1 ht.2 hu.2⟩

end RemovableSingularityLean.IntrinsicFlux
