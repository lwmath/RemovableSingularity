/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnOrdinary
public import RemovableSingularityLean.IntrinsicFlux.FluxBetaLift
import RemovableSingularityLean.IntrinsicFlux.FluxBetaCut
import RemovableSingularityLean.IntrinsicFlux.FluxMomentsCover
import Mathlib.Tactic.Positivity

/-!
# Angular estimate for covectors on the unit normals

§5. Take the derivative of the radially constant lift
at unit normals for the C¹ bound. Its radial derivative vanishes.
The smooth cutoff only modifies the lifted field away from the
position and normal window. Outside the test support the angular
density vanishes independently of the extension.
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
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "U" => ball (0 : E3) 1
local notation "T" => (Set.prod K (sphere (0 : E3) 1))
local notation "μ" => surfaceMeasure E3

theorem flux_turn_sphere {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y : E3, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/8 ∧ ∀ ε : ℝ, 0 < ε → ∀ H d k M L : ℝ,
      ∃ N : ℝ, 0 ≤ N ∧ ∀ (c : E3) (τ : ℝ), ‖c‖ + |τ| / 2 ≤ 1 / 2 →
      let F' := fun y : E3 => F (c + τ • y)
      ∀ {β : E3 × E3 → Cov}, 0 ≤ M → 0 ≤ L → ContDiffOn ℝ ∞ β (U ×ˢ sphere (0:E3) 1) →
      (∀ p ∈ T, ‖β p‖ ≤ M ∧ ‖fderiv ℝ (fluxBetaLift β) p‖ ≤ L) →
      ∀ {S V W K₀ P : Set E3} {A : E3 → Q → E3 × E3} {T₀ : E3 → ℝ → ℝ},
      embedded_surface S → proper_in S W → IsOpen W → stationary (N := E3) F' S W →
      K₀ ⊆ ball (0 : E3) (1 / 4) → 0 < k → 0 < d → d ≤ ρ →
      FluxTurnSelection S V K₀ H d k P A T₀ →
      ∀ {ν : E3 → E3}, (∀ x ∈ S ∩ K, ContinuousWithinAt ν S x ∧
        ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y)) →
      ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
        (∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) →
        let s := fluxRadius S P d k
        let Ω := fluxOmega S P d k
        let J₀ := fluxTraceSum (fluxContributing S P V d k) A T₀ (fun y => f y ^ 2 / s y)
        let W₀ := ∫ y in S, fluxOrdinaryEnergy S f y ∂μ
        IntegrableOn (fluxSurfaceTurn S ν β s f) Ω μ ∧ IntegrableOn (fluxOrdinaryEnergy S f) S μ ∧
        FluxWeightedTrace S s f (fun y => f y ^ 2 / s y) J₀ ∧ J₀ < ⊤ ∧
        |∫ y in Ω, fluxSurfaceTurn S ν β s f y ∂μ| ≤ N * W₀ + ε * J₀.toReal := by
  obtain ⟨ρ,hρ,hρ',ht⟩ := flux_turn_ordinary hl hb hh hf hell
  refine ⟨ρ,hρ,hρ',?_⟩
  intro ε hε H d k M L
  obtain ⟨N,hN,h⟩ := ht ε hε H d k M L
  refine ⟨N,hN,?_⟩
  intro c τ hτ F' β hM hL hβ hval S V W K₀ P A T₀ hs hp ho hstat hK hk hd hρ₀ hsel
    ν hν f htest hm s Ω J₀ W₀
  obtain ⟨hlift,heq⟩ := flux_beta_lift hβ
  obtain ⟨g,hg,hmatch⟩ := flux_beta_cut hlift
  have he (p) (hp : p ∈ T) : g p = β p :=
    (hmatch p hp).eq_of_nhds.trans (heq p (mem_sphere_zero_iff_norm.mp hp.2))
  have hb' (p) (hp : p ∈ T) : ‖g p‖ ≤ M ∧ ‖fderiv ℝ g p‖ ≤ L := by
    rw [he p hp,(hmatch p hp).fderiv_eq]
    exact hval p hp
  obtain ⟨hi,hw,htrace,hj,hbound⟩ :=
    h c τ hτ hM hL hg hb' hs hp ho hstat hK hk hd hρ₀ hsel hν htest hm
  obtain ⟨hfP,_,_,_,_,_,_,_,_,hrad,_⟩ := hsel
  have hΩ : MeasurableSet Ω := measurableSet_fluxOmega hs hfP
  have hae : fluxSurfaceTurn S ν β s f =ᵐ[(μ).restrict Ω] fluxSurfaceTurn S ν g s f := by
    filter_upwards [ae_restrict_mem hΩ] with x hx
    by_cases hz : f x = 0
    · simp [fluxSurfaceTurn,hz]
    have hxv : x ∈ S ∩ V :=
      ⟨hx.1,hm x hx.1 hz (mem_closedBall_self (by positivity))⟩
    obtain ⟨hr,_,_,_,hsub,_⟩ := (hrad (1/4) ⟨by norm_num,le_rfl⟩).2 x hxv
    have hxk : x ∈ K₀ := (hsub (subset_closure
      ⟨hx.1,(intrinsicEDist_self hx.1).trans_lt (ENNReal.ofReal_pos.mpr hr)⟩)).2
    have hx' : x ∈ K := ball_subset_closedBall (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1/2)
      (hK hxk))
    have ht' : (x,ν x) ∈ T :=
      ⟨hx',mem_sphere_zero_iff_norm.mpr (((hν x ⟨hx.1,hx'⟩).2.self_of_nhdsWithin hx.1).1)⟩
    simp only [fluxSurfaceTurn,he _ ht']
  refine ⟨Integrable.congr hi hae.symm,hw,htrace,hj,?_⟩
  rw [integral_congr_ae hae]
  exact hbound

end RemovableSingularityLean.IntrinsicFlux
