/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRadiusError
import RemovableSingularityLean.IntrinsicFlux.FluxRadiusContinuous
import RemovableSingularityLean.IntrinsicFlux.FluxRadiusMeasurable
import RemovableSingularityLean.IntrinsicFlux.FluxExteriorRays
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic.NormNum

/-!
# Measurability of the weighted error on the full surface

§5. The exterior indicator need not
be continuous across the core circles. Keep it separate from
the two locally continuous fields. The finitely many centers and
the exterior terminal images have zero surface measure.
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
local notation "D" => fderiv ℝ

local notation "U" => ball (0 : E3) 1

variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

theorem flux_radius_fields_ae {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hK : K ⊆ ball (0:E3) (1/4)) (hsel : FluxTurnSelection S V K H d k P A T)
    {f : E3 → ℝ}
    (hm : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) :
    let s := fluxRadius S P d k
    let e := fluxDirection S s
    let Y := fun y => Real.log (fluxAdjustedRadius F S P d k y)
    ∀ᵐ x ∂(surfaceMeasure E3).restrict S, f x ≠ 0 →
      0 < s x ∧ ContinuousWithinAt s S x ∧ ContinuousWithinAt (gapBaseGradient S Y) S x ∧
      ContinuousWithinAt (fun y => fluxIntrinsicTensor F S y (gapBaseGradient S Y y)) S x ∧
      ContinuousWithinAt (fun y => (fluxRadialA F S y (e y) / s y) • e y) S x := by
  intro s e Y
  let Ω := fluxOmega S P d k
  have hΩ : MeasurableSet Ω := measurableSet_fluxOmega hs hsel.1
  have hcov : S ⊆ Ω ∪ S \ Ω := fun x hx => or_iff_not_imp_left.mpr fun hn => ⟨hx,hn⟩
  apply ae_restrict_of_ae_restrict_of_subset hcov
  rw [ae_restrict_union_iff]
  constructor
  · filter_upwards [ae_restrict_mem hΩ,flux_exterior_rays hs hd hk hsel] with x hx h hn
    obtain ⟨p,hp,θ,hθ,t,ht,rfl⟩ := h (hm x hx.1 hn)
    have hl₀ := div_pos (mul_pos hk (cappedRadius_pos hs hd (hsel.2.1 hp.1).1))
      (by norm_num : (0:ℝ) < 20)
    exact flux_radius_branch_fields hl hh hf hell hs hd hk hK hsel hp hθ
      (t := t) ⟨hl₀.trans ht.1,ht.2⟩
  have hP : surfaceMeasure E3 P = 0 := by
    let _ := Measure.nullSingletonClass_hausdorff E3 (zero_lt_two : (0 : ℝ) < 2)
    rw [surfaceMeasure,smul_apply,hsel.1.countable.measure_zero,smul_zero]
  filter_upwards [ae_restrict_mem ((measurableSet_gap_surface hs).diff hΩ),
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hP)] with x hx hxp hn
  obtain ⟨p,hp,θ,hθ,t,ht,rfl,_⟩ :=
    flux_core_branch hs hd hk hsel hx.1 (hm x hx.1 hn) hx.2 hxp
  exact flux_radius_branch_fields hl hh hf hell hs hd hk hK hsel hp hθ ht

theorem flux_radius_ae {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hK : K ⊆ ball (0:E3) (1/4)) (hsel : FluxTurnSelection S V K H d k P A T)
    {f : E3 → ℝ} (htest : LocallyLipschitzOn S f)
    (hm : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) :
    AEMeasurable (fun x => f x ^ 2 * ‖fluxRadiusDefect F S P d k x‖ ^ 2)
      ((surfaceMeasure E3).restrict S) := by
  let Ω := fluxOmega S P d k
  let s := fluxRadius S P d k
  let e := fluxDirection S s
  let Z := fun y => Real.log (fluxAdjustedRadius F S P d k y)
  let Y := fun y => fluxIntrinsicTensor F S y (gapBaseGradient S Z y)
  let R := fun y => (fluxRadialA F S y (e y) / s y) • e y
  have hΩ : MeasurableSet Ω := measurableSet_fluxOmega hs hsel.1
  refine flux_radius_measurable (Y := Y) (Z := R) hs hΩ htest ?_
  exact (flux_radius_fields_ae hl hh hf hell hs hd hk hK hsel hm).mono
    fun _ h hn => (h hn).2.2.2

end RemovableSingularityLean.IntrinsicFlux
