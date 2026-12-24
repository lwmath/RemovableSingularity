/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCellPoint
public import RemovableSingularityLean.Weights.BandMomentAngularTrace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# The signed jump in the weak identity

§7. Use the physical weak equation with the taper on
every chosen cell. Dominated convergence applies to the two fixed
volume errors and the varying derivative is integrated in polar coordinates.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "Q" => ℝ × ℝ
local notation "I" => Icc (-π) π
local notation "Θ" => Ioc (-π) π
local notation "R" => cappedRadius

variable {S W V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

local notation "μ" => surfaceMeasure E3

theorem band_moment_cell_integral {F : E3 → E3 → ℝ} {a : ℝ} (ha : 0 < a)
    (hh : ∀ y ∈ ball (0:E3) 1, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hF : ∀ y ∈ ball (0:E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ ball (0:E3) 1, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      a * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    (hs : embedded_surface S) (hp : proper_in S W) (ho : IsOpen W)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    (hd' : d ≤ 1/8) (hK : K ⊆ ball (0:E3) (1/4)) {G : ℝ}
    (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0:E3) (1/2) → massGauss S x ≤ G)
    {D : Set E3} (hD : D ⊆ S) (hm : MeasurableSet D)
    {f : E3 → ℝ} (hf : LocallyLipschitzOn S f)
    (hbuf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V)
    (hz : ∀ x ∈ S, x ∉ D → f =ᶠ[𝓝[S] x] fun _ => 0)
    {Y : E3 → E3} {b : E3 → ℝ}
    (hw : ∀ ψ : E3 → ℝ, (∃ L, LipschitzOnWith L ψ D) → HasCompactSupport (D.domRestrict ψ) →
      let u := fun x => ψ x * b x
      let v := fun x => ⟪Y x,gapBaseGradient S ψ x⟫
      IntegrableOn u D μ ∧ IntegrableOn v D μ ∧ (∫ x in D, u x ∂μ) = (∫ x in D, v x ∂μ) ∧
        ∀ᵐ x ∂(μ).restrict D, DifferentiableWithinAt ℝ ψ S x)
    {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) (η t : ℝ)
    {ν : E3 → E3} (hν : ∀ x ∈ S, ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hpos : ∀ x ∈ S, 0 < ‖x‖)
    (hY : ContinuousOn (fun x => f x^2 • (svAreaFactor • Y x)) S) :
    let Z := fluxContributing S P V d k
    let ψ := bandPsi φ η t
    let s := fluxRadius S P d k
    let r := fluxAdjustedRadius F S P d k
    let z := fun x => ψ (r x) / ψ (s x) - 1
    let g := fun x => f x^2 * (1 + z x)
    let Y₁ := fun x => svAreaFactor • Y x
    let r' := fun x v => s x * exp (fluxCoreWeight S P d k x * fluxIntrinsicRatio F S x v)
    let y := fun (p : Z) θ => (A p (fluxClosedStop (T p) θ,θ)).1
    let v := fun (p : Z) θ => (A p (fluxClosedStop (T p) θ,θ)).2
    ∀ ε : Z → ℝ, (∀ p, ε p = 1 ∨ ε p = -1) →
    (∀ p : Z, ∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
      let X := fun z => (A p z).1
      fderiv ℝ X q (1,0) = (A p q).2 ∧
      fderiv ℝ X q (0,1) = (ε p * fluxPolarDensity (A p) q) • tubeCross (ν (X q)) (A p q).2 ∧
      q.1/2 ≤ fluxPolarDensity (A p) q) →
    let j := fun p θ => ε p * (f (y p θ)^2 * (ψ (r' (y p θ) (v p θ))/ψ (s (y p θ))-1) *
      ⟪tubeCross (ν (y p θ)) (Y₁ (y p θ)),deriv (y p) θ⟫)
    IntegrableOn (bandMomentDefect S Y b g) S μ →
      (∫ x in S, bandMomentDefect S Y b g x ∂μ) = -(∑' p : Z, ∫ θ in -π..π, j p θ) := by
  intro Z ψ s r z g Y₁ r' y v ε hε hor j hi
  obtain ⟨hb,u,hu⟩ := band_moment_cell_sequence ha hh hF hell hs hp ho hd hk hsel hd' hK hG
    hsmall hGauss hD hm hf hbuf hz hw hc η t
  have hψ (w : ℝ) : 0 < ψ w := exp_pos _
  have hψ' : ContinuousOn ψ (Ioi 0) := (band_psi_smooth hc η t).continuousOn
  have hu₁ := fun n => (hu n).1
  have hu₂ := fun n => (hu n).2.1
  have he := fun n => (hu n).2.2.1
  let g' := fun n x => f x^2 * (1 + u n x * z x)
  have hg (n) : IntegrableOn (bandMomentDefect S Y b (g' n)) S μ ∧
      (∫ x in S, bandMomentDefect S Y b (g' n) x ∂μ) = 0 := by
    obtain ⟨h₁,h₂,h₃⟩ := (hu n).2.2.2
    refine ⟨h₁.sub h₂,?_⟩
    exact (integral_sub h₁ h₂).trans (sub_eq_zero.mpr h₃)
  have hbuf' (x) (hx : x ∈ S) (hx' : f x ≠ 0) : closedBall x (13/4*d) ⊆ V :=
    (closedBall_subset_closedBall (by linarith only [hd])).trans (hbuf x hx hx')
  have hz' (x) : 0 ≤ 1 + z x := by
    unfold z
    rw [← add_sub_assoc,add_sub_cancel_left]
    exact (div_pos (hψ _) (hψ _)).le
  have hb' : IntegrableOn (bandMomentDefect S Y b (fun x => f x^2)) S μ := hb.1.sub hb.2.1
  let l := fun (p : Z) => k * R S d p / 20
  let τ := fun (p : Z) => fluxClosedStop (T p)
  let X := fun (p : Z) q => (A p q).1
  let ρ := fun (p : Z) (q : Q) => ψ ((l p + q.1) * exp (fluxRadiusCut (q.1 / l p) *
    fluxIntrinsicRatio F S (X p q) (A p q).2)) / ψ (l p + q.1) - 1
  let B := fun p q => (ε p * ρ p q) • tubeCross (ν (X p q)) (f (X p q)^2 • Y₁ (X p q))
  let w := fun p n (q : Q) => bandMomentKernel (l p) n (τ p q.2 - q.1) *
    (⟪B p q,fderiv ℝ (X p) q (0,1)⟫ + ⟪B p q,fderiv ℝ (X p) q (1,0)⟫ * deriv (τ p) q.2)
  refine band_moment_cell_balance hs hd hk hsel hu₁ hu₂ he hbuf' hb' hi hg
    (fun x hx h => band_moment_defect_zero hs hx (hpos x hx) hz' hu₁ h Y b)
    (fun x hx h hΩ => band_moment_defect_core hx hd hk hs hsel he (hbuf' x hx h) hΩ F hψ f Y b)
    w (fun p => ∫ θ in -π..π, j p θ) ?_ ?_
  · intro p
    exact band_moment_angular_trace ha hh hF hell hs hp ho hd hd' hk hK hsel hν
      (f := f) (Y := Y₁) hY hψ hψ' p.2 (ε p)
  intro p n
  exact band_moment_cell_point ha hh hF hell hs hp ho hd hk hsel hd' hK hG hsmall hGauss
    p.2 hν hpos (hε p) (hor p) hf (hu₂ n) (he n p p.2) hc η t Y b

end RemovableSingularityLean.Weights
