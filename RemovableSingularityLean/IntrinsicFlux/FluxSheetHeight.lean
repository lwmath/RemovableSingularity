/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnHit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One height for all starting balls

§5. An intersection found using the second terminal
center lies in the uniqueness ball for the first one. This uses
intrinsic proximity of the returns and is unaffected by other sheets.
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

/-- A single signed displacement, with the original distance estimate
relative to every admissible center. -/
@[expose] def FluxSheetHeight (S Y : Set E3) (ν : E3 → E3) (s : E3 → ℝ)
    (F : ℝ → E3 → E3 → Prop) (b : ℝ) (f : E3 → ℝ) : Prop :=
  ∀ p ∈ S, ∀ x ∈ Y, D S x p < E (b*s x) →
    let y := fluxShiftPoint F (2*π*s x,x)
    p + f p • ν p ∈ S ∧ D S y (p + f p • ν p) ≤ E (8*dist p y) ∧ |f p| ≤ 9*dist p y

theorem flux_turn_lands (hY : FluxTurnEnds S V Y ν (fluxRadius S P d k) F D₁ δ c)
    (hδ : δ ∈ Ioc (0:ℝ) (1/1000000)) (hb : b ∈ Ioc (0:ℝ) (1/8)) (hsmall : 3*b ≤ δ)
    (hc : 3*b ≤ c) {p x z : E3} (hx : x ∈ Y) (hz : z ∈ Y)
    (hd : D S x p < E (b * fluxRadius S P d k x))
    (hd' : D S z p < E (b * fluxRadius S P d k z)) :
    let s := fluxRadius S P d k
    let y := fun w => fluxShiftPoint F (2*π*s w,w)
    ∀ t : ℝ, p + t • ν p ∈ S → D S (y z) (p+t • ν p) ≤ E (8*dist p (y z)) →
      FluxLands S ν (y x) p (s x) t := by
  intro s y t ht hq
  have hr : 0 < s x := (hY.1 x hx).2.2.2.1
  have hδ' := hδ.1
  obtain ⟨hl,_,hret⟩ := hY.2 b hb hc hsmall x hx z hz ⟨p,hd.le,hd'.le⟩
  have hd₁ : dist p (y z) ≤ 4*δ*s z := (flux_base_close hY hδ hb hsmall hz hd').2.1
  refine ⟨ht,(intrinsicEDist_triangle S (y x) (y z) _).trans_lt
    ((add_le_add hret hq).trans_lt ?_)⟩
  change E (56*δ*s x) + E (8*dist p (y z)) < _
  change s z ≤ 2*s x at hl
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
  linarith only [hd₁,mul_le_mul_of_nonneg_left hl hδ'.le,
    mul_le_mul_of_nonneg_right hδ.2 hr.le,hr]

theorem flux_sheet_height (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hY : FluxTurnEnds S V Y ν (fluxRadius S P d k) F D₁ δ c)
    (hδ : δ ∈ Ioc (0:ℝ) (1/1000000)) (hb : b ∈ Ioc (0:ℝ) (1/8)) (hsmall : 3*b ≤ δ)
    (hc : 3*b ≤ c) : ∃ f, FluxSheetHeight S Y ν (fluxRadius S P d k) F b f := by
  let s := fluxRadius S P d k
  let y := fun w => fluxShiftPoint F (2*π*s w,w)
  let H := fun (p x : E3) (t : ℝ) => p+t • ν p ∈ S ∧
    D S (y x) (p+t • ν p) ≤ E (8*dist p (y x)) ∧ |t| ≤ 9*dist p (y x)
  have he (p : E3) : ∃ t, p ∈ S → ∀ x ∈ Y, D S x p < E (b*s x) → H p x t := by
    by_cases h : p ∈ fluxTurnDomain S Y s b
    · obtain ⟨hp,z,hz,hz'⟩ := h
      obtain ⟨t,ht⟩ := (flux_turn_hit hs hsel hK hν hY hδ hb hsmall hz hp hz').1
      refine ⟨t,fun _ x hx hd => ?_⟩
      obtain ⟨⟨u,hu⟩,huniq⟩ := flux_turn_hit hs hsel hK hν hY hδ hb hsmall hx hp hd
      have h₁ := flux_turn_lands hY hδ hb hsmall hc hx hz hd hz' t ht.1 ht.2.1
      have h₂ := flux_turn_lands hY hδ hb hsmall hc hx hx hd hd u hu.1 hu.2.1
      rw [huniq t u h₁ h₂]
      exact hu
    exact ⟨0,fun hp x hx hd => (h ⟨hp,x,hx,hd⟩).elim⟩
  choose f hf using he
  exact ⟨f,hf⟩

end RemovableSingularityLean.IntrinsicFlux
