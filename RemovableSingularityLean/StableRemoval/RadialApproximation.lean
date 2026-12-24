/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialAngular
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two frozen angular forms in the radial test

§7. After fixing the requested accuracy, choose one smooth
primitive. The full turn estimate controls the actual transverse
coefficient, and only the derivative of the primitive remains.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory Asymptotics
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux Weights
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => radialMeasure
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
/-- The sum L[Dₑn] + β[Dᵥn] evaluated at position zero, including f² γ. -/
@[expose] noncomputable def radialFrozen (F : E3 → E3 → ℝ) (S : Set E3)
    (N e : E3 → E3) (f : E3 → ℝ) (x : E3) : ℝ :=
  radialAngular S N e f (fun p => (fluxLFrame F p).toContinuousLinearMap) x +
    radialSpeed N x * (f x^2 * fluxBetaSphere F (0,N x)
      (‖x‖ • svShape S N x (tubeCross (N x) (e x))))

theorem radial_frozen_approx {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1)
    (hh : ∀ y z : E3, ∀ t : ℝ, F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {ι : Type*} {p : Filter ι} {θ : ι → ℝ} {f : ι → E3 → ℝ}
    {S : Set E3} {N e : E3 → E3} {A C η : ℝ}
    (hs : embedded_surface S) (hp : proper_in S (U \ {0})) (hstat : stationary F S (U \ {0}))
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hme : AEStronglyMeasurable e ((μ).restrict S))
    (he : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0)
    (hγ : ∀ x ∈ S, radialSpeed N x • (‖x‖ • tubeCross (N x) (e x)) = tubeCross (N x) x)
    (hη : 0 < η) (hθ : Tendsto θ p (𝓝 0))
    (hfamily : ∀ᶠ i in p, 0 < θ i ∧
      (∃ J, LipschitzOnWith J (f i) S) ∧ HasCompactSupport (S.domRestrict (f i)) ∧
      (∀ y ∈ closure {x ∈ S | f i x ≠ 0}, y ∈ S ∧ ‖y‖ < min (1/8) (L/L⁻¹)) ∧
      (∫ x in S, f i x^2 ∂μ) = 1 ∧
      (∫ x in S, ‖x‖^2 * ‖gapBaseGradient S (f i) x‖^2 +
        f i x^2 * ‖x‖^2 * gapBaseCurvature S x^2 ∂μ) ≤ A * (θ i)^2)
    (hmoment : ∀ᶠ i in p,
      (∫ x in S, f i x^2 * relativeCurvatureRadius S x ^ (-(2+η)) ∂μ) ≤ C) :
    ∀ σ : ℝ, 0 < σ → ∃ B : Data → Cov, ContDiff ℝ ∞ B ∧
      (∀ p ∈ fluxFrames, B p p.1.2 = 0) ∧
      ∀ᶠ i in p,
        let J := radialAngular S N e (f i) (fluxAngularD B)
        let I := radialFrozen F S N e (f i)
        IntegrableOn I S μ ∧ IntegrableOn J S μ ∧
          |(∫ x in S, J x ∂μ) - (∫ x in S, I x ∂μ)| ≤ σ * (2+|A|) * θ i := by
  let v := fun x => tubeCross (N x) (e x)
  have hv : AEStronglyMeasurable v ((μ).restrict S) := by
    have hu : Continuous (fun p : E3 × E3 => tubeCrossL p.1 p.2) :=
      (tubeCrossL.continuous.comp continuous_fst).clm_apply continuous_snd
    exact hu.comp_aestronglyMeasurable
      ((hc.aestronglyMeasurable (measurableSet_gap_surface hs)).prodMk hme)
  have ht (x) (hx : x ∈ S) : ‖v x‖ = 1 ∧ ⟪N x,v x⟫ = 0 := by
    obtain ⟨ho,hu⟩ := flux_oriented_frame (hn x hx).1 (he x hx).1 (he x hx).2
    exact ⟨ho.1 1,hu 1⟩
  obtain ⟨hβ,hβ'⟩ := radial_beta hL hL' hh hf hell hs hp hstat hc hn hv ht hγ hη hθ
    hfamily hmoment
  have hcL := flux_L_continuous hL hf (fun y hy n hn => (hell y hy n hn).2.2)
  obtain ⟨_,_,happ⟩ := flux_approximation hL (fun y _ => hh y) hf
    (fun y hy n hn => (hell y hy n hn).2.2)
  intro σ hσ
  obtain ⟨B,_,_,_,hB,_,hb,_,ha⟩ := happ σ hσ
  refine ⟨B,hB,fun p hp => (hb p hp).1,?_⟩
  have h₀ : (0:E3) ∈ closedBall 0 (1/2) := mem_closedBall_self (by norm_num)
  filter_upwards [hfamily,hθ.eventually (gt_mem_nhds zero_lt_one),hβ,hβ'.def hσ]
    with i hi hi' hji hsmall
  obtain ⟨ht',hl,hk,_,hm,hE⟩ := hi
  obtain ⟨hI,hJ,hbound⟩ := radial_angular_approx hs hp hc hn he hme hl hk ht' hi'.le
    hσ.le hm hE hcL hB (fun x hx =>
      (ha 0 h₀ _ _ (hn _ hx).1 (he _ hx).1 (he _ hx).2).trans (by linarith only [hσ]))
  refine ⟨Integrable.add hI hji,hJ,?_⟩
  dsimp only [radialFrozen,radialSpeed]
  unfold v at hji hsmall
  rw [integral_add hI hji]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg ht'.le] at hsmall
  rw [← sub_sub]
  refine (abs_sub _ _).trans ((add_le_add hbound hsmall).trans_eq ?_)
  ring

end RemovableSingularityLean.StableRemoval
