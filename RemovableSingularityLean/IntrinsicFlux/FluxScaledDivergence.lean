/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRaySum
public import RemovableSingularityLean.IntrinsicFlux.FluxScaledRadial
import RemovableSingularityLean.IntrinsicFlux.FluxScaledGauss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weighted divergence with the radial correction absorbed

§5. Fix the Gauss bound and the
coefficient bound before choosing the smoothing tolerance or
rescaling. Absorb any prescribed positive fraction of the finite
jump. Two signed terms remain on the left, the radial derivative
of the Lipschitz test and the angular derivative of the normal.
The moving curvature energy still occurs on the right.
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

private theorem flux_divergence_group (a b c d e : ℝ≥0∞) :
    a + (b + ((c + d) + e)) = a + b + (c + e) + d := by
  ac_rfl

theorem flux_scaled_divergence {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ ρ C M N : ℝ, 1 ≤ N ∧ 0 < ρ ∧ ρ ≤ 1/8 ∧ 0 < C ∧ 0 < M ∧ ∀ σ : ℝ, 0 < σ →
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
        let b := fun p q => fluxRadialA F' S (A p q).1 (A p q).2
        let x := fun p => fluxTestDensity (A p) (b p) f (a p)
        let z := fun p : Z => fluxTurningDensity (A p) ν β f (a p) (ε p)
        let J₀ := fluxTraceSum Z A T₀ (fun y => f y ^ 2 / s y)
        let W₀ := ∫⁻ y in S, fluxEnergy S f y ∂μ
        let D₀ := E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H))
        let C₀ := E N * (D₀ * W₀)
        (∀ p : Z, IntegrableOn (x p) (J p) ∧ IntegrableOn (z p) (J p)) ∧ J₀ < ⊤ ∧
        ∀ u ∈ Ioc (0 : ℝ) (1/4), ∀ δ : ℝ, 0 < δ →
        E svAreaFactor * E ((l - δ) * J₀.toReal - (∑' p : Z, ∫ q in J p, x p q) -
          (∑' p : Z, ∫ q in J p, z p q)) ≤
          C₀ + C₀ +
          ((E (4*L+M) + E M * D₀) * W₀ +
          E (|τ| * C) * (∫⁻ y in S, E (f y ^ 2 / s y) ∂μ) +
          E σ * (W₀ ^ (1 / (2 : ℝ)) * (∫⁻ y in S, E ((f y / s y)^2) ∂μ) ^ (1 / (2 : ℝ))) +
          E (2*(π*M)) * W₀) +
          (E ((2*(π*M)) ^ 2 / (4 * δ)) *
              (E (4/(u/4)) * ∫⁻ y in S, fluxStarEnergy S s f u y ∂μ) +
            E ((π*M) * (k/5)) * (D₀ * W₀)) := by
  obtain ⟨ρ,C,M,hρ,hρ',hC,hM,h⟩ := flux_scaled_radial hl hb hh hf hell
  obtain ⟨N,hN,hflow⟩ := flux_scaled_flow_radial hl hb hh hf hell
  obtain ⟨G,hG,hGauss⟩ := flux_scaled_gauss hl hb hh hf hell
  have hc : ContinuousAt (fun d : ℝ => G * (2*d)^2) 0 :=
    (continuous_const.mul ((continuous_const.mul continuous_id).pow 2)).continuousAt
  have he : ∀ᶠ d : ℝ in 𝓝 0, G * (2*d)^2 < 1 / 8 := hc.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨η,hη,hsmall⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min ρ (η/2),C,M,N,hN,by positivity,(min_le_left _ _).trans hρ',hC,hM,?_⟩
  intro σ hσ
  obtain ⟨B₀,β₀,L,hL,hp'⟩ := h σ hσ
  refine ⟨B₀,β₀,L,hL,?_⟩
  intro c τ hτ F' B β
  obtain ⟨hB,hβ,hc,hc',hest⟩ := hp' c τ hτ
  refine ⟨hB,hβ,hc,hc',?_⟩
  intro S V W K₀ P H d k A T₀ hs hp ho hstat hK hk hd hr hsel ν hν Z
  obtain ⟨hr',hd₁⟩ := le_min_iff.mp hr
  have hd₂ := hr'.trans hρ'
  have hsmall' : G * (2*d)^2 < 1 / 8 := by
    apply hsmall
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hd]
    linarith only [hη,hd₁]
  have hGauss' := hGauss hτ hs hstat
  obtain ⟨ε,hε,hor,hst⟩ := hest hs hp ho hstat hK hk hd hr' hsel hν
  refine ⟨ε,hε,hor,?_⟩
  intro f htest hm s J a b x z J₀ W₀ D₀ C₀
  obtain ⟨hi,hbnd⟩ := hst htest hm
  obtain ⟨hint,hj,hsum⟩ := flux_ray_sum hs hp ho hd hd₂ hk hK hsel hν htest hG
    hsmall'.le hGauss' (F := F') (hflow hτ hs hstat) hβ hl.le (zero_le_one.trans hN) hm ε hi
  refine ⟨hint,hj,?_⟩
  intro u hu δ hδ
  apply flux_ray_absorb hδ.le hj
  refine (hsum.trans (add_le_add le_rfl (hbnd u hu δ hδ))).trans_eq ?_
  exact flux_divergence_group _ _ _ _ _

end RemovableSingularityLean.IntrinsicFlux
