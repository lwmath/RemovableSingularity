/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAngularTolerance
public import RemovableSingularityLean.IntrinsicFlux.FluxRadiusReal
import RemovableSingularityLean.IntrinsicFlux.FluxStarComparison
import RemovableSingularityLean.OneSidedCurvature.MassPatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Angular estimate with ordinary energy

§5. Fix the moving radius independently of the tolerance.
The constant depends on the covector bounds, before the choice of
the smooth field. Use the same jump integral as the signed bound.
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

theorem flux_turn_ordinary {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y : E3, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/8 ∧ ∀ ε : ℝ, 0 < ε → ∀ H d k M L : ℝ,
      ∃ N : ℝ, 0 ≤ N ∧ ∀ (c : E3) (τ : ℝ), ‖c‖ + |τ| / 2 ≤ 1 / 2 →
      let F' := fun y : E3 => F (c + τ • y)
      ∀ {β : E3 × E3 → Cov}, 0 ≤ M → 0 ≤ L → ContDiff ℝ ∞ β →
      (∀ p ∈ T, ‖β p‖ ≤ M ∧ ‖fderiv ℝ β p‖ ≤ L) →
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
  obtain ⟨ρ,hρ,hρ',ht⟩ := flux_angular_tolerance hl hb hh hf hell
  obtain ⟨D₀,hD,hcomp⟩ := flux_star_comparison hl hb (fun y _ => hh y) hf hell
  refine ⟨ρ,hρ,hρ',?_⟩
  intro ε hε H d k M L
  let u := (1:ℝ) / 1048576
  have hu : u ∈ Ioc (0:ℝ) (1/4) := by unfold u; constructor <;> norm_num
  obtain ⟨N,hN,h⟩ := ht u hu ε hε H d k M L
  refine ⟨(N * (1 + D₀)).toReal,ENNReal.toReal_nonneg,?_⟩
  intro c τ hτ F' β hM hL hβ hval S V W K₀ P A T₀ hs hp ho hstat hK hk hd hρ₀ hsel
    ν hν f htest hm s Ω J₀ W₀
  obtain ⟨hi,hraw⟩ := h c τ hτ hM hL hβ hval hs hp ho hstat hK hk hd hρ₀ hsel hν htest hm
  have hm' (p) (hp : p ∈ S) (hn : f p ≠ 0) : closedBall p (13/4*d) ⊆ V :=
    (closedBall_subset_closedBall (by linarith only [hd])).trans (hm p hp hn)
  have hmass : FluxPatchStationary F S := ⟨c,τ,hτ,massStationary.of_open ho hp.1 hstat⟩
  have hw := hcomp hs hmass hK (hρ₀.trans hρ') hsel u ⟨hu.1,le_rfl⟩ htest hm'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,htest'⟩ := hsel
  obtain ⟨hj,_,_,_,_,_,_,hmeas,hfin,_⟩ := htest' htest hm'
  let m := (μ).restrict S
  let W₂ := ∫⁻ y in S, fluxEnergy S f y ∂μ
  have hn (x) : 0 ≤ fluxOrdinaryEnergy S f x := by unfold fluxOrdinaryEnergy; positivity
  have ha : AEMeasurable (fluxOrdinaryEnergy S f) m :=
    hmeas.ennreal_toReal.congr (ae_of_all _ fun x => ENNReal.toReal_ofReal (hn x))
  have he : W₂.toReal = W₀ :=
    (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) ha.aestronglyMeasurable).symm
  have hf' : IntegrableOn (fluxOrdinaryEnergy S f) S μ :=
    ⟨ha.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all m hn)).mpr hfin⟩
  refine ⟨hi,hf',hj.1,hj.2.1,?_⟩
  have h₁ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hN
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,hD⟩)) hfin
  have h₂ := ENNReal.mul_lt_top (a := E ε) ENNReal.ofReal_lt_top hj.2.1
  have hW := mul_le_mul_right (add_le_add (le_refl W₂) hw) N
  rw [← one_add_mul,← mul_assoc] at hW
  have hx := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_lt_top.mpr ⟨h₁,h₂⟩).ne).mp
    (hraw.trans (add_le_add hW le_rfl))
  rw [ENNReal.toReal_add h₁.ne h₂.ne,ENNReal.toReal_mul,he,ENNReal.toReal_ofReal_mul _ _ hε.le] at hx
  exact hx

end RemovableSingularityLean.IntrinsicFlux
