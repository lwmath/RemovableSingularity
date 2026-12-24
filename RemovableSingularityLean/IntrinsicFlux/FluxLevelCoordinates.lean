/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxLevelCoarea
public import RemovableSingularityLean.IntrinsicFlux.FluxLevelMeasure
public import RemovableSingularityLean.IntrinsicFlux.FluxLevelUnit
import Mathlib.Tactic.Choose

/-!
# Oriented arclength coordinates for all shifted levels in a fan

§5. Use the same length coordinate for the
parametrization and for integration. It is the identity when the
radial time leaves the strip, where the angular set is empty.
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

/-- The selected arclength parameters, taking only angles strictly before a tie. -/
@[expose] def fluxLevelDomain (a : ℝ → ℝ ≃o ℝ) (ε l : ℝ)
    (T : ℝ → ℝ) (r : ℝ) : Set ℝ :=
  (fun θ => a r (ε*θ)) '' fluxLevelAngles l r T

/-- Position in the positively oriented arclength coordinate on the slice. -/
@[expose] noncomputable def fluxLevelPoint (A : Q → E3 × E3)
    (a : ℝ → ℝ ≃o ℝ) (ε l r u : ℝ) : E3 :=
  (A (r-l, ε * (a r).symm u)).1

theorem flux_level_coordinates {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {ν : E3 → E3} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    let X := fun q => (A p q).1
    let l := k * cappedRadius S d p / 20
    let s := fluxRadius S P d k
    (∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
      D X q (0,1) = (ε * fluxPolarDensity (A p) q) • tubeCross (ν (X q)) (A p q).2 ∧
      q.1/2 ≤ fluxPolarDensity (A p) q) →
    ∃ a : ℝ → ℝ ≃o ℝ, (∀ r u : ℝ, a r u = if r-l ∈ Ioo 0 (2*d)
      then ∫ t in (0:ℝ)..u, fluxPolarDensity (A p) (r-l, ε*t) else u) ∧
    ∀ r : ℝ, let I := fluxLevelDomain a ε l (T p) r
      let g := fluxLevelPoint (A p) a ε l r
      MeasurableSet I ∧ (∀ w : E3 → ℝ≥0∞,
        (∫⁻ u in I, w (g u)) = fluxLevelIntegral (A p) (T p) l w r) ∧
      ∀ u ∈ I, g u ∈ fluxOmega S P d k ∧ s (g u) = r ∧ g u ∉ fluxInterface S s ∧
        let v := tubeCross (ν (g u)) (fluxDirection S s (g u))
        HasDerivAt g v u ∧ ‖v‖ = 1 := by
  intro X l s hor
  have hh (r : ℝ) (ht : r-l ∈ Ioo 0 (2*d)) :=
    flux_level_unit hs hproper ho hd hk hsel hp (ν := ν) (θ := 0) hε ht hor
  simp only [zero_add] at hh
  choose! b hb using hh
  let a := fun r => if r-l ∈ Ioo 0 (2*d) then b r else OrderIso.refl ℝ
  refine ⟨a,?_,?_⟩
  · intro r u
    by_cases h : r-l ∈ Ioo 0 (2*d)
    · simpa only [a,ite_eq_left h] using (hb r h).2.1 u
    simp only [a,ite_eq_right h,OrderIso.refl_apply]
  intro r I g
  obtain ⟨_,hm,hslice⟩ := (flux_level_slice hs hd hk hsel hp).2.2.2 r
  by_cases ht : r-l ∈ Ioo 0 (2*d)
  · have he : a r = b r := ite_eq_left ht
    have ha (u) : HasDerivAt (a r) (fluxPolarDensity (A p) (r-l,ε*u)) u := by
      rw [he]
      exact (hb r ht).2.2.1 u
    have hu := flux_level_measure (j := fun t => fluxPolarDensity (A p) (r-l,t)) hε
      (fun _ => norm_nonneg _) ha hm
    refine ⟨(hu 0).1,fun w => (hu (fun θ => w (X (r-l,θ)))).2,?_⟩
    intro u hu
    have hθ : ε * (a r).symm u ∈ fluxLevelAngles l r (T p) := by
      obtain ⟨θ,hθ,rfl⟩ := hu
      rw [OrderIso.symm_apply_apply]
      rcases hε with rfl|rfl <;> simpa using hθ
    obtain ⟨_,hs',hx,hn,hin⟩ := hslice _ hθ
    refine ⟨hx,hs',hn,?_⟩
    have hd : fluxDirection S s (g u) = (A p (r-l,ε * (a r).symm u)).2 :=
      flux_direction_eq hin
    rw [hd]
    unfold g fluxLevelPoint
    rw [he]
    exact (hb r ht).2.2.2.2.2.2 u
  have hL : fluxLevelAngles l r (T p) = ∅ :=
    eq_empty_of_forall_notMem fun θ hθ => ht (hslice θ hθ).1
  have hI : I = ∅ := by simp [I,fluxLevelDomain,hL]
  simp [hI,fluxLevelIntegral,hL]

end RemovableSingularityLean.IntrinsicFlux
