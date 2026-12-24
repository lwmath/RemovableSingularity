/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
public import RemovableSingularityLean.IntrinsicFlux.FluxSignedFan
import RemovableSingularityLean.IntrinsicFlux.FluxSlice
import Mathlib.Tactic.Positivity

/-!
# The integrated signed correction with the original scale factor

§5. Apply the estimate to
the actual signed integrand. The centers, flows and stopping times
are exactly those in the moment, circle and jump estimates. Only
the open minimizing segments are needed for domination.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ

local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "U" => ball (0 : E3) 1
local notation "T" => (Set.prod K (sphere (0 : E3) 1))

open MeasureTheory
open scoped ENNReal
local notation "Q" => ℝ × ℝ
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

theorem flux_integrated_correction {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ ρ C M : ℝ, 0 < ρ ∧ 0 < C ∧ 0 < M ∧ ∀ σ : ℝ, 0 < σ →
    ∃ B₀ : Data → Cov, ∃ β₀ : E3 × E3 → Cov, ∃ L : ℝ, 0 < L ∧
      ∀ (c : E3) (τ : ℝ), ‖c‖ + |τ| / 2 ≤ 1 / 2 →
      let F' := fun y : E3 => F (c + τ • y)
      let B := B₀ ∘ fluxScaleFrame c τ
      let β := β₀ ∘ fluxScalePoint c τ
      ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ β ∧
      (∀ p ∈ fluxFrames, B p p.1.2 = 0 ∧ ‖B p‖ ≤ π * M ∧
        ‖fluxAngularD B p‖ ≤ 2*M ∧ ‖fderiv ℝ B p‖ ≤ L) ∧
      (∀ p ∈ T, β p p.2 = 0 ∧ ‖β p‖ ≤ M ∧ ‖fderiv ℝ β p‖ ≤ L) ∧
      ∀ {S V W K₀ P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T₀ : E3 → ℝ → ℝ},
      embedded_surface S → proper_in S W → IsOpen W → massStationary F' S →
      K₀ ⊆ ball (0 : E3) (1 / 4) → 0 < k → 0 < d → d ≤ ρ →
      FluxTurnSelection S V K₀ H d k P A T₀ →
      ∀ {ν : E3 → E3}, (∀ x ∈ S ∩ K, ContinuousWithinAt ν S x ∧
        ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y)) →
      ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
        (∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) →
        let Z := fluxContributing S P V d k
        let s := fluxRadius S P d k
        let J := fun p => fluxParams S P d k p (A p)
        let v := fun p => fluxSignedDensity F' S (A p) ν B β f (k * cappedRadius S d p / 20)
        let j := fun p => fluxPolarDensity (A p)
        let I := ∫⁻ y in fluxOmega S P d k, fluxCorrectionCost S s f L M (|τ| * C) σ y ∂μ
        let W₀ := ∫⁻ y in S, fluxEnergy S f y ∂μ
        let D₀ := E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H))
        (∀ p ∈ Z, IntegrableOn (fun q => v p q * j p q) (J p)) ∧
        Summable (fun p : Z => ∫ q in J p, v p q * j p q) ∧
        E svAreaFactor * E |∑' p : Z, ∫ q in J p, v p q * j p q| ≤ I ∧
        I < ⊤ ∧ I ≤ (E (4*L+M) + E M * D₀) * W₀ +
          E (|τ| * C) * (∫⁻ y in S, E (f y ^ 2 / s y) ∂μ) +
          E σ * (W₀ ^ (1 / (2 : ℝ)) * (∫⁻ y in S, E ((f y / s y)^2) ∂μ) ^ (1 / (2 : ℝ))) := by
  obtain ⟨ρ,C,M,hρ,hC,hM,h⟩ := flux_signed_fan hl hb hh hf hell
  refine ⟨ρ,C,M,hρ,hC,hM,?_⟩
  intro σ hσ
  obtain ⟨B₀,β₀,L,hL,hp'⟩ := h σ hσ
  refine ⟨B₀,β₀,L,hL,?_⟩
  intro c τ hτ F' B β
  obtain ⟨hB,hβ,hc,hc',hest⟩ := hp' c τ hτ
  refine ⟨hB,hβ,hc,hc',?_⟩
  intro S V W K₀ P H d k A T₀ hs hp ho hstat hK hk hd hr hsel ν hν f htest hm Z s J v j I W₀ D₀
  obtain ⟨_,hPK,_,_,_,_,_,_,_,_,_,_,_,_,_,hfan,_,_,htest'⟩ := hsel
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcost⟩ := htest' htest hm
  obtain ⟨hfin,hbnd,hsum⟩ := hcost hL.le hM.le (mul_nonneg (abs_nonneg τ) hC.le) hσ.le
  have he (p) (hpZ : p ∈ Z) :
      AEMeasurable (v p) (volume.restrict (massBeforeCut (J p))) ∧
      ∀ q ∈ massBeforeCut (J p), E |v p q| ≤ fluxCorrectionCost S s f L M (|τ| * C) σ (A p q).1 := by
    obtain ⟨⟨a,b,δ,hδ,ha,hb,hab,hA,h0,_⟩,_,_,_,hstop⟩ := hfan p hpZ
    have hl := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK hpZ.1).1))
      (by norm_num : (0 : ℝ) < 20)
    have hJ : IsSigmaCompact (J p) := flux_params_sigma hs hpZ.1 hk hδ hA
      (fun θ => congrArg Prod.fst (h0 θ))
    have hmeas : MeasurableSet (massBeforeCut (J p)) := by
      obtain ⟨K',hK',hu⟩ := (mass_before_cut hJ).1
      exact hu ▸ MeasurableSet.iUnion fun n => (hK' n).measurableSet
    refine hest hs hp ho hstat (mem_ball_zero_iff.mp (hK (hPK hpZ.1).2)) hδ hd hr hA h0
      ha hb hab hν htest.continuousOn hl hmeas ?_
    intro q hq
    have hθ : q.2 ∈ Ioc (-π) π := hq.1.1.2
    obtain ⟨hT,ht,_,_,herr⟩ := hstop q.2 hθ
    have hq' : q.1 ∈ Ioo (k * cappedRadius S d p / 20) (T₀ p q.2) := by
      rw [← (flux_params_slice hθ hT.2 hl ht).2]
      exact hq
    have hpos := hl.trans hq'.1
    exact ⟨⟨hpos,hq.1.1.1.2⟩,hq.1.2,herr q.1 ⟨hpos,hq'.2⟩⟩
  obtain ⟨hi,hsumm,habs⟩ := hsum v (fun p h => (he p h).1) (fun p h => (he p h).2)
  exact ⟨hi,hsumm,habs,hfin,hbnd⟩

end RemovableSingularityLean.IntrinsicFlux
