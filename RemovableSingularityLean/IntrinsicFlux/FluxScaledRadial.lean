/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxBoundarySum
public import RemovableSingularityLean.IntrinsicFlux.FluxScaledStokes

/-!
# Integrated radial correction after the interface cancellation

§5. The Stokes boundary terms are eliminated, with
an arbitrary positive coefficient on the jump mass. The trace
uses the moving curvature supremum. The normal covector term is
still present in the radial integrand for the turning estimate.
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

theorem flux_scaled_radial {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ ρ C M : ℝ, 0 < ρ ∧ ρ ≤ 1/8 ∧ 0 < C ∧ 0 < M ∧ ∀ σ : ℝ, 0 < σ →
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
        let Z := fluxContributing S P V d k
        ∃ ε : Z → ℝ, (∀ p, ε p = 1 ∨ ε p = -1) ∧
        (∀ p : Z, ∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
          let R := fderiv ℝ (fun z => (A p z).1) q
          let e := fluxOrientedFrame (ν (A p q).1) (A p q).2
          R (1,0) = e 0 ∧ R (0,1) = (ε p * ‖R (0,1)‖) • e 1 ∧
            ⟪R (0,1),e 1⟫ = ε p * ‖R (0,1)‖ ∧ q.1/2 ≤ ‖R (0,1)‖) ∧
        ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
        (∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) →
        let s := fluxRadius S P d k
        let J := fun p => fluxParams S P d k p (A p)
        let a := fun p => k * cappedRadius S d p / 20
        let r := fun p : Z => fluxRadialDensity F' S (A p) ν β f (a p) (ε p)
        let W₀ := ∫⁻ y in S, fluxEnergy S f y ∂μ
        let D₀ := E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H))
        (∀ p : Z, IntegrableOn (r p) (J p)) ∧
        ∀ u ∈ Ioc (0 : ℝ) (1/4), ∀ δ : ℝ, 0 < δ →
        E svAreaFactor * E |∑' p : Z, ∫ q in J p, r p q| ≤
          ((E (4*L+M) + E M * D₀) * W₀ +
          E (|τ| * C) * (∫⁻ y in S, E (f y ^ 2 / s y) ∂μ) +
          E σ * (W₀ ^ (1 / (2 : ℝ)) * (∫⁻ y in S, E ((f y / s y)^2) ∂μ) ^ (1 / (2 : ℝ))) +
          E (2*(π*M)) * W₀) +
          ((E ((2*(π*M)) ^ 2 / (4 * δ)) *
              (E (4/(u/4)) * ∫⁻ y in S, fluxStarEnergy S s f u y ∂μ) +
            E svAreaFactor * (E δ * fluxTraceSum Z A T₀ (fun x => f x ^ 2 / s x))) +
            E ((π*M) * (k/5)) * (D₀ * W₀)) := by
  obtain ⟨ρ,C,M,hρ,hρ',hC,hM,h⟩ := flux_scaled_stokes hl hb hh hf hell
  refine ⟨ρ,C,M,hρ,hρ',hC,hM,?_⟩
  intro σ hσ
  obtain ⟨B₀,β₀,L,hL,hp'⟩ := h σ hσ
  refine ⟨B₀,β₀,L,hL,?_⟩
  intro c τ hτ F' B β
  obtain ⟨hB,hβ,hc,hc',hest⟩ := hp' c τ hτ
  refine ⟨hB,hβ,hc,hc',?_⟩
  intro S V W K₀ P H d k A T₀ hs hp ho hstat hK hk hd hr hsel ν hν Z
  obtain ⟨ε,hε,hor,hst⟩ := hest hs hp ho hstat hK hk hd hr hsel hν
  refine ⟨ε,hε,hor,?_⟩
  intro f htest hm s J a r W₀ D₀
  obtain ⟨hi,hbnd⟩ := hst htest hm
  refine ⟨fun p => (hi p).1,?_⟩
  intro u hu δ hδ
  have hsum := flux_boundary_sum hs hp ho hd (hr.trans hρ') hk hK hsel hν htest hB hM
    (fun p h => ⟨(hc p h).2.1,(hc p h).2.2.1⟩) hm ε hε
    (fun p q hq => ⟨(hor p q hq).1,(hor p q hq).2.1⟩) u hu δ hδ
  let X := ∑' p : Z, ∫ q in J p, r p q
  let Y := ∑' p : Z, ε p * ∫ θ in -π..π, fluxTurnBoundary (A p) ν B f (a p) (T₀ p) θ
  have htri : E |X| ≤ E |X + Y| + E |Y| := by
    simp only [← Real.eNorm_eq_ofReal_abs]
    exact (congrArg (fun z : ℝ => ‖z‖ₑ) (add_sub_cancel_right X Y).symm).le.trans
      eNorm_sub_le
  refine (mul_le_mul_right htri (E svAreaFactor)).trans ?_
  rw [mul_add]
  exact add_le_add hbnd hsum

end RemovableSingularityLean.IntrinsicFlux
