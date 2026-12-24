/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftIncrement
public import RemovableSingularityLean.IntrinsicFlux.FluxNormalShort
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftLimit

/-!
# Measurable normal and velocity on the shifted levels

§5. Choose the measurable representatives before
choosing the displacement. They agree pointwise at both ends of
each available shift. The velocity integrates to the full change
of the normal, with zero used at unavailable times.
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

private theorem endpoints_at_zero {ι : Type} {L : ι → ℝ → ℝ} {g : ι → Q → E3}
    {B : Set ℝ} {t : ℝ} {x y : E3} (h : FluxShiftRel L g B t x y) :
    let F := FluxShiftRel L g B
    (0,x) ∈ fluxShiftDomain F ∧ (0,y) ∈ fluxShiftDomain F := by
  intro F
  obtain ⟨_,r,hr,p,i,j,u,v,hp,rfl,rfl⟩ := h
  have he (k z) (hz : z ∈ Ioo 0 (L k r)) : (0,g k (r,z)) ∈ fluxShiftDomain F := by
    have hl := hz.1.trans hz.2
    exact ⟨_,le_rfl,r,hr,[k],k,k,z,z,⟨rfl,rfl,by simp,by simpa using hl,hz,hz,by simp⟩,rfl,rfl⟩
  exact ⟨he i u hp.2.2.2.2.1,he j v hp.2.2.2.2.2.1⟩

variable {S V P : Set E3} {d k : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}


theorem flux_normal_shift {K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hd' : d ≤ 1/8) (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftLevels L g B) :
    let F := FluxShiftRel L g B
    let s := fluxRadius S P d k
    ∃ N v : E3 → E3, Measurable N ∧ Measurable v ∧
      (∀ x, (0,x) ∈ fluxShiftDomain F → N x = ν x ∧ v x = fluxNormalSpeed S ν s x ∧
        x ∈ S ∩ closedBall (0 : E3) (1/2) ∧ ‖v x‖ ≤ gapBaseCurvature S x) ∧
      ∀ t x y, F t x y →
        (0,x) ∈ fluxShiftDomain F ∧ (0,y) ∈ fluxShiftDomain F ∧
        IntegrableOn (fluxShiftVector F v x) (Ioc 0 t) ∧
        (∫ z in Ioc 0 t, fluxShiftVector F v x z) = N y - N x := by
  intro F s
  obtain ⟨N,hn,he⟩ := flux_normal_short hs hd' hK hν hsel ha B
  have hm := (flux_shift_maps hsel ha hb).1
  obtain ⟨v,hv,hd⟩ := flux_shift_limit hm hn
  have heq (x) (hx : (0,x) ∈ fluxShiftDomain F) : v x = fluxNormalSpeed S ν s x := by
    obtain ⟨_,_,_,γ,hγ,h₀,hγ'⟩ := he x hx
    exact hd x γ _ hγ h₀ hγ'
  refine ⟨N,v,hn,hv,?_,?_⟩
  · intro x hx
    obtain ⟨h,hS,hb',_⟩ := he x hx
    exact ⟨h,heq x hx,hS,(congrArg norm (heq x hx)).trans_le hb'⟩
  intro t x y h
  obtain ⟨hx,hy⟩ := endpoints_at_zero h
  have hw : fluxShiftVector F v x = fluxShiftVector F (fluxNormalSpeed S ν s) x := by
    funext z
    by_cases hz : (z,x) ∈ fluxShiftDomain F
    · have h' : F z x (fluxShiftPoint F (z,x)) := (hm.2.2.1 _ _ _).mpr ⟨hz,rfl⟩
      unfold fluxShiftVector
      rw [indicator_of_mem hz,indicator_of_mem hz,Function.comp_apply,Function.comp_apply]
      exact heq _ (endpoints_at_zero h').2
    simp [fluxShiftVector,hz]
  refine ⟨hx,hy,?_⟩
  rw [hw,(he x hx).1,(he y hy).1]
  exact flux_shift_increment hs hd' hK hν hsel ha hb h

end RemovableSingularityLean.IntrinsicFlux
