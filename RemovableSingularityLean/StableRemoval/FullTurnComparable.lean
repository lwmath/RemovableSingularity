/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnMoment
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Changing the radius in the higher moment

§7. The comparison is needed only on the support of the
test, and only the upper bound for the replacement radius enters.
This also allows the replacement radius to vary with the index.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria Weights
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "ν" => radialMeasure
local notation "Cov" => E3 →L[ℝ] ℝ

/-- Transfer a finite moment for a replacement relative radius d to
the one with the prescribed cap r/100. -/
theorem full_turn_moment_compare {S : Set E3} {f d : E3 → ℝ} {η Q C : ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hf : ContinuousOn f S)
    (hη : 0 < η) (hQ : 0 < Q)
    (hd : ∀ x ∈ S, f x ≠ 0 → 0 < d x ∧ d x ≤ Q * relativeCurvatureRadius S x)
    (hi : IntegrableOn (fun x => f x^2 * d x ^ (-(2+η))) S ν)
    (hu : (∫ x in S, f x^2 * d x ^ (-(2+η)) ∂ν) ≤ C) :
    (∫ x in S, f x^2 * relativeCurvatureRadius S x ^ (-(2+η)) ∂ν) ≤ Q^(2+η) * C := by
  let D := relativeCurvatureRadius S
  let G := fun x => f x^2 * D x ^ (-(2+η))
  have hm := measurableSet_gap_surface hs
  have hpos (x) (hx : x ∈ S) : 0 < D x :=
    div_pos (full_turn_radius_pos hs hp hx)
      (norm_pos_iff.mpr (show x ≠ 0 from (hp.1 hx).2))
  have hc : ContinuousOn G S := (hf.pow 2).mul
    ((initial_radius_continuous hs hp).rpow_const (fun x hx => .inl (hpos x hx).ne'))
  have hcmp (x) (hx : x ∈ S) : G x ≤ Q^(2+η) * (f x^2 * d x ^ (-(2+η))) := by
    by_cases hz : f x = 0
    · simp [G,hz]
    obtain ⟨hl,hu'⟩ := hd x hx hz
    have hh := Real.rpow_le_rpow_of_nonpos hl hu' (by linarith only [hη] : -(2+η) ≤ 0)
    rw [Real.mul_rpow hQ.le (hpos x hx).le,Real.rpow_neg hQ.le] at hh
    have hd' := (inv_mul_le_iff₀ (Real.rpow_pos_of_pos hQ _)).mp hh
    unfold G D
    exact (mul_le_mul_of_nonneg_left hd' (sq_nonneg _)).trans_eq (mul_left_comm _ _ _)
  have hg : IntegrableOn G S ν := by
    refine (hi.const_mul (Q^(2+η))).mono' (hc.aestronglyMeasurable hm) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ G x from
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hpos x hx).le _))]
    exact hcmp x hx
  refine (setIntegral_mono_on hg (hi.const_mul (Q^(2+η))) hm hcmp).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hQ.le _)

private theorem full_turn_form_bounds {β : E3 → Cov}
    (hβ : ∀ n ∈ sphere (0:E3) 1, ContDiffAt ℝ 1 β n) :
    ∃ B : ℝ, 0 ≤ B ∧ ContinuousOn β (sphere 0 1) ∧
      (∀ n : E3, ‖n‖ = 1 → ‖β n‖ ≤ B) ∧
      ∀ n n' : E3, ‖n‖ = 1 → ‖n'‖ = 1 → ‖β n - β n'‖ ≤ B * ‖n - n'‖ := by
  have hc : ContinuousOn β (sphere 0 1) :=
    fun n hn => (hβ n hn).continuousAt.continuousWithinAt
  have hlip : LocallyLipschitzOn (sphere 0 1) β := by
    intro n hn
    obtain ⟨C,V,hV,hC⟩ := (hβ n hn).exists_lipschitzOnWith
    exact ⟨C,V,mem_nhdsWithin_of_mem_nhds hV,hC⟩
  have hk := isCompact_sphere (0:E3) 1
  obtain ⟨K,hK⟩ := hk.exists_bound_of_continuousOn hc
  obtain ⟨C,hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk hlip
  refine ⟨max C.val K,C.property.trans (le_max_left _ _),hc,
    fun n hn => (hK n (mem_sphere_zero_iff_norm.mpr hn)).trans (le_max_right _ _),?_⟩
  intro n n' hn hn'
  have hu := hC.dist_le_mul n (mem_sphere_zero_iff_norm.mpr hn)
    n' (mem_sphere_zero_iff_norm.mpr hn')
  rw [dist_eq_norm,dist_eq_norm] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- The angular limits for a C¹ representative of a one-form
near the unit sphere, with a comparable radius in the moment. -/
theorem full_turn_comparable {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1)
    (hh : ∀ y z : E3, ∀ t : ℝ, F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {ι : Type*} {p : Filter ι} {θ : ι → ℝ} {f : ι → E3 → ℝ}
    {S : Set E3} {N v : E3 → E3} {β : E3 → Cov} {A Q C η : ℝ} {d : ι → E3 → ℝ}
    (hs : embedded_surface S) (hp : proper_in S (U \ {0})) (hstat : stationary F S (U \ {0}))
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hv : AEStronglyMeasurable v ((ν).restrict S))
    (ht : ∀ x ∈ S, ‖v x‖ = 1 ∧ ⟪N x,v x⟫ = 0)
    (hγ : ∀ x ∈ S, Real.sqrt (1 - (⟪x,N x⟫/‖x‖)^2) • (‖x‖ • v x) = tubeCross (N x) x)
    (hβ : ∀ n ∈ sphere (0:E3) 1, ContDiffAt ℝ 1 β n) (hQ : 0 < Q)
    (hη : 0 < η) (hθ : Tendsto θ p (𝓝 0))
    (hfamily : ∀ᶠ i in p, 0 < θ i ∧
      (∃ J, LipschitzOnWith J (f i) S) ∧ HasCompactSupport (S.domRestrict (f i)) ∧
      (∀ y ∈ closure {x ∈ S | f i x ≠ 0}, y ∈ S ∧ ‖y‖ < min (1/8) (L/L⁻¹)) ∧
      (∫ x in S, f i x^2 ∂ν) = 1 ∧
      (∫ x in S, ‖x‖^2 * ‖gapBaseGradient S (f i) x‖^2 +
        f i x^2 * ‖x‖^2 * gapBaseCurvature S x^2 ∂ν) ≤ A * (θ i)^2)
    (hmoment : ∀ᶠ i in p,
      (∀ x ∈ S, f i x ≠ 0 → 0 < d i x ∧ d i x ≤ Q * relativeCurvatureRadius S x) ∧
      IntegrableOn (fun x => f i x^2 * d i x ^ (-(2+η))) S ν ∧
      (∫ x in S, f i x^2 * d i x ^ (-(2+η)) ∂ν) ≤ C) :
    let γ := fun x => Real.sqrt (1 - (⟪x,N x⟫ / ‖x‖)^2)
    let I := fun i x => f i x^2 * β (N x) (‖x‖ • svShape S N x (v x))
    let J := fun i x => γ x * I i x
    (∀ᶠ i in p, IntegrableOn (I i) S ν ∧ IntegrableOn (J i) S ν ∧
      (∫ x in S, f i x^2 * (⟪x,N x⟫/‖x‖)^2 ∂ν) ≤ (1+A)*θ i) ∧
      Tendsto (fun i => (∫ x in S, J i x ∂ν) / θ i) p (𝓝 0) ∧
      Tendsto (fun i => (∫ x in S, I i x ∂ν) / θ i) p (𝓝 0) := by
  obtain ⟨B,hB,hβc,hb,hlipβ⟩ := full_turn_form_bounds hβ
  refine full_turn_moment (C := Q^(2+η)*C) hL hL' hh hf hell hs hp hstat hc hn hv ht hγ
    hB hβc hb hlipβ hη hθ hfamily ?_
  filter_upwards [hfamily,hmoment] with i hi hi'
  exact full_turn_moment_compare hs hp hi.2.1.choose_spec.continuousOn hη hQ
    hi'.1 hi'.2.1 hi'.2.2

end RemovableSingularityLean.StableRemoval
