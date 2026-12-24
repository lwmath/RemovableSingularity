/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxFanCorrection
public import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart

/-!
# The signed correction on minimizing segments

§5. Use a continuous unit normal on the
working patch only. A matching local equation makes the signed
density independent of any choice of inverse chart.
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
local notation "Q" => ℝ × ℝ
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem flux_signed_fan {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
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
      ∀ {S W : Set E3} {A : Q → E3 × E3} {p a₀ b₀ : E3} {d δ : ℝ},
      embedded_surface S → proper_in S W → IsOpen W → massStationary F' S →
      ‖p‖ < 1 / 4 → 0 < δ → 0 < d → d ≤ ρ → MassFlowOn S A (Ioo (-δ) (2*d)) →
      (∀ θ, A (0,θ) = (p,rayDirection a₀ b₀ θ)) → ‖a₀‖ = 1 → ‖b₀‖ = 1 → ⟪a₀,b₀⟫ = 0 →
      ∀ {ν : E3 → E3}, (∀ x ∈ S ∩ K, ContinuousWithinAt ν S x ∧
        ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y)) →
      ∀ {f s : E3 → ℝ} {r₀ : ℝ} {I : Set Q}, ContinuousOn f S → 0 < r₀ →
        MeasurableSet I → (∀ q ∈ I, q.1 ∈ Ioo 0 (2*d) ∧ s (A q).1 = r₀ + q.1 ∧
          fluxError S s (A q).1 = fluxPolarError A r₀ q) →
        let v := fluxSignedDensity F' S A ν B β f r₀
        AEMeasurable v (volume.restrict I) ∧
          ∀ q ∈ I, ENNReal.ofReal |v q| ≤ fluxCorrectionCost S s f L M (|τ| * C) σ (A q).1 := by
  obtain ⟨ρ,C,M,hρ,hC,hM,h⟩ := flux_fan_correction hl hb hh hf hell
  refine ⟨ρ,C,M,hρ,hC,hM,?_⟩
  intro σ hσ
  obtain ⟨B₀,β₀,L,hL,hp'⟩ := h σ hσ
  refine ⟨B₀,β₀,L,hL,?_⟩
  intro c τ hτ F' B β
  obtain ⟨hB,hβ,hc,hc',hest⟩ := hp' c τ hτ
  refine ⟨hB,hβ,hc,hc',?_⟩
  intro S W A p a₀ b₀ d δ hs hp ho hstat hpos hδ hd hr hA h0 ha hb hab ν hν f s r₀ I hf hr₀ hI hq v
  obtain ⟨j,hj⟩ := hest hs hp ho hstat hpos hδ hd hr hA h0 ha hb hab
  have ht (q) (h : q ∈ I) : q.1 ∈ Ioo (-δ) (2*d) :=
    ⟨(neg_lt_zero.mpr hδ).trans (hq q h).1.1,(hq q h).1.2⟩
  have hcA : ContinuousOn A I := fun q h => (hA _ (ht q h) q.2).2.continuousAt.continuousWithinAt
  have hm : MapsTo (fun q => (A q).1) I S := fun q h => (hA _ (ht q h) q.2).1.1
  have hn := fun q (h : q ∈ I) => hν (A q).1 ⟨hm h,(hj q (hq q h).1).1⟩
  constructor
  · exact flux_signed_measurable hI hcA
      (fun q h => (hn q h).1.comp (f := fun z => (A z).1) (hcA.fst q h) hm)
      (hf.comp hcA.fst hm) hβ.continuous
  intro q h
  obtain ⟨h₁,h₂,h₃⟩ := hq q h
  obtain ⟨g,hg,he⟩ := flux_normal_chart hs (hm h) (hn q h).1 (hn q h).2
  obtain ⟨_,G,hG⟩ := hj q h₁
  obtain ⟨ε,R,_,hR,hbnd,_⟩ := hG g hg
  have hu := (hbnd 0 (mem_ball_self hR)).2.2.2.2.2.2
  simp only [fluxPolarShift,fluxPolarParam,PiLp.zero_apply,add_zero,Prod.mk.eta] at hu
  obtain ⟨hcost,heq⟩ := hu f s r₀ hr₀ h₂ h₃
  change ENNReal.ofReal |fluxSignedDensity F' S A ν B β f r₀ q| ≤ _
  rw [heq ν he]
  exact hcost

end RemovableSingularityLean.IntrinsicFlux
