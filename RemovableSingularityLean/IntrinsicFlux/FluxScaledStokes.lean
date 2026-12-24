/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxStokesBound
public import RemovableSingularityLean.IntrinsicFlux.FluxStokesCell
public import RemovableSingularityLean.IntrinsicFlux.FluxIntegratedCorrection
import RemovableSingularityLean.IntrinsicFlux.FluxScaledGauss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose

/-!
# The radial correction up to the signed boundary sum

§5. Choose orientations on the selected fans before the
test. Apply Stokes on the same cells as the signed correction estimate.
The extra energy coefficient depends on the uniform covector bound.
The terminal and core contributions remain inside a single signed sum.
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

theorem flux_scaled_stokes {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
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
        let g := fun p : Z => fluxTurnBoundary (A p) ν B f (a p) (T₀ p)
        let W₀ := ∫⁻ y in S, fluxEnergy S f y ∂μ
        let D₀ := E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H))
        (∀ p : Z, IntegrableOn (r p) (J p) ∧ IntervalIntegrable (g p) volume (-π) π) ∧
        E svAreaFactor * E |(∑' p : Z, ∫ q in J p, r p q) +
            ∑' p : Z, ε p * ∫ θ in -π..π, g p θ| ≤
          (E (4*L+M) + E M * D₀) * W₀ +
          E (|τ| * C) * (∫⁻ y in S, E (f y ^ 2 / s y) ∂μ) +
          E σ * (W₀ ^ (1 / (2 : ℝ)) * (∫⁻ y in S, E ((f y / s y)^2) ∂μ) ^ (1 / (2 : ℝ))) +
          E (2*(π*M)) * W₀ := by
  obtain ⟨ρ,C,M,hρ,hC,hM,h⟩ := flux_integrated_correction hl hb hh hf hell
  obtain ⟨G,hG,hGauss⟩ := flux_scaled_gauss hl hb hh hf hell
  have hc : ContinuousAt (fun d : ℝ => G * (2*d)^2) 0 :=
    (continuous_const.mul ((continuous_const.mul continuous_id).pow 2)).continuousAt
  have he : ∀ᶠ d : ℝ in 𝓝 0, G * (2*d)^2 < 1 / 8 := hc.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨η,hη,hsmall⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min ρ (min (η/2) (1/8)), C,M,by positivity,
    (min_le_right _ _).trans (min_le_right _ _),hC,hM,?_⟩
  intro σ hσ
  obtain ⟨B₀,β₀,L,hL,hp'⟩ := h σ hσ
  refine ⟨B₀,β₀,L,hL,?_⟩
  intro c τ hτ F' B β
  obtain ⟨hB,hβ,hc,hc',hest⟩ := hp' c τ hτ
  refine ⟨hB,hβ,hc,hc',?_⟩
  intro S V W K₀ P H d k A T₀ hs hp ho hstat hK hk hd hr hsel ν hν Z
  obtain ⟨hr',hr''⟩ := le_min_iff.mp hr
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hr''
  have hsmall' : G * (2*d)^2 < 1 / 8 := by
    apply hsmall
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hd]
    linarith only [hη,hd₁]
  have hGauss' := hGauss hτ hs hstat
  choose ε hε hor using fun p : Z =>
    flux_turn_orientation hs hp ho hd hd₂ hK hsel p.property hν hG hsmall'.le hGauss'
  refine ⟨ε,hε,hor,?_⟩
  intro f htest hm s J a r g W₀ D₀
  obtain ⟨hi,_,hbnd,_,hcost⟩ := hest hs hp ho hstat hK hk hd hr' hsel hν htest hm
  let w := fun p => fluxTurnTest (A p) ν B f
  have hh (p) (hz : p ∈ Z) := flux_turn_test hs hp ho hd hd₂ hk hK hsel hz hν hG
    hsmall'.le hGauss' htest hB (M := π*M) (fun y hy => (hc y hy).2.1)
  obtain ⟨hw,hws⟩ := flux_test_sum hsel htest hm (C := 2*(π*M)) (by positivity) w
    (fun p hz => (hh p hz).1) (fun p hz => (hh p hz).2)
  have he (p : Z) := flux_stokes_cell (F := F') (β := β) hs hp ho hd hd₂ hk hK hsel
    p.property hν htest hB (hε p) (fun q hq => (hor p q hq).2.2)
    (hi p p.property) (hw p p.property)
  refine ⟨fun p => ⟨(he p).1,(he p).2.1⟩,?_⟩
  have hz : Z.Finite := hsel.1.subset fun _ h => h.1
  exact flux_stokes_bound (r := fun p : Z => ∫ q in J p, r p q)
    (b := fun p : Z => ∫ θ in -π..π, g p θ) (J := fun p : Z => J p) (w := fun p : Z => w p)
    hz hε (fun p => (he p).2.2) (hbnd.trans hcost) hws


end RemovableSingularityLean.IntrinsicFlux
