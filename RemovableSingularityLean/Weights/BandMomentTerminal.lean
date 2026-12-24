/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentTerminalRegular
public import RemovableSingularityLean.Weights.BandMomentTerminalJump
public import RemovableSingularityLean.Weights.BandPsi
import RemovableSingularityLean.IntrinsicFlux.FluxTurnOrientation
import RemovableSingularityLean.IntrinsicFlux.FluxScaledGauss
import RemovableSingularityLean.IntrinsicFlux.FluxScalePatch
import RemovableSingularityLean.OneSidedCurvature.MassPatch
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The boundary term on a scaled annulus

§7. The orientation comes from the same selected
geodesics. Only the original field on the open test domain enters
the boundary estimate.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "Q" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "U" => ball (0 : E3) 1

theorem band_moment_terminal {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hF : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) :
    ∃ r₀ G : ℝ, 0 < r₀ ∧ 0 ≤ G ∧ ∀ (c : E3) (R : ℝ), ‖c‖ + |R|/2 ≤ 1/2 →
    let I := fun x => F (c + R • x)
    ∀ {S W V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}
      {ν : E3 → E3}, embedded_surface S → proper_in S W → IsOpen W →
    stationary (N := E3) I S W → d ∈ Ioc (0:ℝ) r₀ → 0 < k → K ⊆ ball (0:E3) (1/4) →
    FluxTurnSelection S V K H d k P A T →
    ContinuousOn ν S → (∀ x ∈ S, euclideanUnitNormal S x (ν x)) →
    let Z := fluxContributing S P V d k
    let s := fluxRadius S P d k
    let r := fun x v => s x * exp (fluxCoreWeight S P d k x * fluxIntrinsicRatio I S x v)
    let y := fun (p : Z) θ => (A p (fluxClosedStop (T p) θ,θ)).1
    let v := fun (p : Z) θ => (A p (fluxClosedStop (T p) θ,θ)).2
    d ≤ 1/8 ∧ G * (2*d)^2 ≤ 1/8 ∧
    (∀ x ∈ S, x ∈ closedBall (0:E3) (1/2) → massGauss S x ≤ G) ∧
    ∃ ε : Z → ℝ, (∀ p, ε p = 1 ∨ ε p = -1) ∧
      (∀ p : Z, ∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
        let X := fun z => (A p z).1
        D X q (1,0) = (A p q).2 ∧
        D X q (0,1) = (ε p * fluxPolarDensity (A p) q) • tubeCross (ν (X q)) (A p q).2 ∧
        q.1/2 ≤ fluxPolarDensity (A p) q) ∧
      ∀ {f : E3 → ℝ} {Y : E3 → E3} {V₀ : Set E3} {φ : ℝ → ℝ},
      LocallyLipschitzOn S f → (∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) →
      (∀ x ∈ V₀, V₀ ∈ 𝓝[S] x) → ContinuousOn Y V₀ →
      (∀ x ∈ S, x ∉ V₀ → f =ᶠ[𝓝[S] x] fun _ => 0) →
      ContDiff ℝ ∞ φ → ∀ η t : ℝ,
      let ψ := bandPsi φ η t
      let g := fun p θ => ε p * (f (y p θ)^2 * (ψ (r (y p θ) (v p θ))/ψ (s (y p θ))-1) *
        ⟪tubeCross (ν (y p θ)) (Y (y p θ)),deriv (y p) θ⟫)
      let J := fluxTraceSum Z A T (fun x => f x^2 * ‖Y x‖ * bandMomentJump I S P d k ψ x)
      (∀ p, IntervalIntegrable (g p) volume (-π) π) ∧
        ENNReal.ofReal |∑' p : Z, ∫ θ in -π..π, g p θ| ≤ J := by
  obtain ⟨G,hG,hgauss⟩ := flux_scaled_gauss hl hb hh hF hell
  refine ⟨min (1/8) (1/(32*(1+G))),G,by positivity,hG,?_⟩
  intro c R hR I S W V K P H d k A T ν hs hp ho hstat hd hk hK hsel hc hunit Z s r y v
  obtain ⟨hd',hd₀⟩ := le_min_iff.mp hd.2
  have hd₁ := (le_div_iff₀ (by positivity : 0 < 32*(1+G))).mp hd₀
  have hsmall : G * (2*d)^2 ≤ 1/8 := by
    have hu : d^2 ≤ d := by
      rw [sq]
      exact mul_le_of_le_one_right hd.1.le (hd'.trans (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left hu hG,hd₁,hd.1]
  have hG' := hgauss hR hs (massStationary.of_open ho hp.1 hstat)
  have hν (x) (hx : x ∈ S) : ContinuousWithinAt ν S x ∧
      ∀ᶠ z in 𝓝[S] x, euclideanUnitNormal S z (ν z) :=
    ⟨hc x hx,(eventually_mem_nhdsWithin).mono hunit⟩
  choose ε hε hor using fun p : Z =>
    flux_turn_orientation hs hp ho hd.1 hd' hK hsel p.property
      (fun x hx => hν x hx.1) hG hsmall hG'
  refine ⟨hd',hsmall,hG',ε,hε,fun p q hq =>
    ⟨(hor p q hq).1,(hor p q hq).2.1,(hor p q hq).2.2.2⟩,?_⟩
  intro f Y V₀ φ hf hbuf hv hy hz hφ η t ψ g J
  obtain ⟨_,hh',hF',hell'⟩ := flux_scale_inputs hb hh hF hell hR
  have hψ (x) : 0 < ψ x := exp_pos _
  have hw := band_moment_terminal_continuous hv hf.continuousOn hy hz
  have hi (p : Z) : IntervalIntegrable (g p) volume (-π) π :=
    band_moment_terminal_regular hl hh' hF' hell' hs hp ho hd.1 hd' hk hK hsel hν
      hw hψ (band_psi_smooth hφ η t).continuousOn p.property (ε p)
  refine ⟨hi,band_moment_terminal_jump hs hp ho hd.1 hk hsel hν hf ?_ I Y hψ ε hε
    (fun p q hq => ⟨(hor p q hq).1,(hor p q hq).2.1⟩) hi⟩
  exact fun x hx hn => (closedBall_subset_closedBall (by linarith only [hd.1])).trans (hbuf x hx hn)

end RemovableSingularityLean.Weights
