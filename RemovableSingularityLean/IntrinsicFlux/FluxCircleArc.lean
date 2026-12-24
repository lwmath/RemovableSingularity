/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxNormalIntegral
import RemovableSingularityLean.IntrinsicFlux.FluxUnique
import Mathlib.Tactic.Linarith

/-!
# Polar angle and limiting directions on a closed level arc

§5. Recover the angle by inverting the arclength
coordinate. This chooses a continuous one-sided direction at
each end, independently of any choice on the interface.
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

/-- Angular coordinate along a level interval, including its endpoints. -/
@[expose] noncomputable def fluxCircleAngle (a : ℝ ≃o ℝ) (ε b u : ℝ) : ℝ :=
  ε * a.symm (u + a b)

theorem flux_circle_arc {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    (r : ℝ) (i : ↥(fluxContributing S P V d k) × ℕ) (hl : 0 < L i r) :
    let l := k * cappedRadius S d i.1 / 20
    let s := fluxRadius S P d k
    let γ := fun u => g i (r,u)
    let θ := fluxCircleAngle (a i.1 r) (ε i.1) (b i r)
    let e := fun u => (A i.1 (r-l,θ u)).2
    let v := fun u => tubeCross (ν (γ u)) (e u)
    let I := Icc 0 (L i r)
    0 < r ∧ θ 0 = ε i.1*b i r ∧ θ (L i r) = ε i.1*c i r ∧
      Continuous θ ∧ ContinuousOn γ I ∧ ContinuousOn e I ∧ ContinuousOn v I ∧
      ∀ u ∈ Ioo 0 (L i r), θ u ∈ Ioc (-π) π ∧ r-l ∈ Ioo l (T i.1 (θ u)) ∧
        γ u = (A i.1 (r-l,θ u)).1 ∧ s (γ u) = r ∧
        fluxDirection S s (γ u) = e u ∧ HasDerivAt γ (v u) u := by
  intro l s γ θ e v I
  obtain ⟨hlen,hends,hpos⟩ := ((ha.2 i.1).2 r).2.2.1 i.2
  obtain ⟨_,_,_,_,ht,hγ,_⟩ := hends hl
  have hh := flux_arc_half hs hd' hK hν hsel ha r i hl
  have hθ : Continuous θ :=
    continuous_const.mul ((a i.1 r).symm.continuous.comp (continuous_id.add continuous_const))
  have hℓ : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd
    (hsel.2.1 i.1.property.1).1)) (by norm_num)
  have ht' : r-l ∈ Ioo 0 (2*d) := ht
  have hA := (flux_turn_continuous hs hproper ho hd hk hsel i.1.property).1
  have he : Continuous e := by
    refine continuous_iff_continuousAt.mpr fun u => ?_
    exact (hA _ ht' (θ u)).2.continuousAt.snd.comp (f := fun z => (r-l,θ z))
      (continuousAt_const.prodMk hθ.continuousAt)
  have hν' : ContinuousOn (ν ∘ γ) I := fun u hu =>
    (hν _ (hh u hu)).1.comp (f := γ) (hγ.continuousOn u hu) (fun z hz => (hh z hz).1)
  have hv : ContinuousOn v I :=
    (tubeCrossL.continuous.comp_continuousOn hν').clm_apply he.continuousOn
  refine ⟨hℓ.trans (sub_pos.mp ht'.1),by simp [θ,fluxCircleAngle],?_,hθ,hγ.continuousOn,
    he.continuousOn,hv,?_⟩
  · unfold θ fluxCircleAngle
    change L i r = a i.1 r (c i r) - a i.1 r (b i r) at hlen
    rw [hlen,sub_add_cancel,OrderIso.symm_apply_apply]
  intro u hu
  obtain ⟨hdom,hx,_,hr,_,hder,_⟩ := hpos u hu
  obtain ⟨φ,hφ,hφ'⟩ := hdom
  have heq : θ u = φ := by
    unfold θ fluxCircleAngle
    rw [← hφ',OrderIso.symm_apply_apply]
    rcases (ha.1.1 i.1).1 with h|h <;> simp [h]
  have hφ₀ : φ ∈ Ioc (-π) π ∧ 2*l < r ∧ r < l + T i.1 φ := hφ
  have hdir : fluxDirection S s (γ u) = e u := by
    have hg : γ u = (A i.1 (r-l,θ u)).1 := hx
    unfold e
    rw [hg,heq]
    exact flux_direction_eq (((flux_level_slice hs hd hk hsel i.1.property).2.2.2 r).2.2 φ hφ).2.2.2.2
  refine ⟨heq.symm ▸ hφ₀.1,?_,hx,hr,hdir,?_⟩
  · rw [heq]
    constructor <;> linarith only [hφ₀.2.1,hφ₀.2.2]
  unfold v
  rw [← hdir]
  exact hder

end RemovableSingularityLean.IntrinsicFlux
