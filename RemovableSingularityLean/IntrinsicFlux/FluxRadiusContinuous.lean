/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRadiusCoefficients
public import RemovableSingularityLean.IntrinsicFlux.FluxCoreWeightSmooth
import RemovableSingularityLean.IntrinsicFlux.FluxBranchSmooth
import RemovableSingularityLean.IntrinsicFlux.FluxRadiusRayData
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum

/-!
# Local continuity of both vector fields on the strict rays

§5. Construct a C¹ representative of
the corrected logarithm using the local branch and the same cutoff
on the two sides of the core circle. The exterior indicator is
applied separately.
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

theorem flux_radius_branch_fields {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hK : K ⊆ ball (0:E3) (1/4)) (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {θ t : ℝ} (hθ : θ ∈ Ioc (-π) π) (ht : t ∈ Ioo 0 (T p θ)) :
    let s := fluxRadius S P d k
    let x := (A p (t,θ)).1
    let e := fluxDirection S s
    let Y := fun y => Real.log (fluxAdjustedRadius F S P d k y)
    0 < s x ∧ ContinuousWithinAt s S x ∧ ContinuousWithinAt (gapBaseGradient S Y) S x ∧
      ContinuousWithinAt (fun y => fluxIntrinsicTensor F S y (gapBaseGradient S Y y)) S x ∧
      ContinuousWithinAt (fun y => (fluxRadialA F S y (e y) / s y) • e y) S x := by
  intro s x e Y
  obtain ⟨hx,_,_,u,hu,_,ha,_⟩ := flux_ray_branch hs hd hk hsel hp hθ ht
  obtain ⟨_,hx',_,hpos,_⟩ := flux_radius_ray_data hs hd hk hK hsel hp hθ ht
  obtain ⟨g,hg⟩ := hs x hx.1
  obtain ⟨v,hv,he,hv',ht',hp'⟩ := flux_branch_smooth hs hx.1 hu ha hg
  have heq : s =ᶠ[𝓝[S] x] u := ha.mono fun _ hy => hy.1
  have hu₀ : 0 < u x := hpos.trans_eq (heq.self_of_nhdsWithin hx.1)
  obtain ⟨χ,hχ,hχ'⟩ := flux_core_weight_smooth hs hd hk hsel hx.1 hu heq
  obtain ⟨hb,hbe,hc,hP⟩ := flux_radius_coefficients hl hh hf hell hs hx.1 hx' hg hv' ht' hp'
  let a := fun y => ((y,gapLocalNormal g y),fluxOrientedFrame (gapLocalNormal g y) (v y))
  let Z := fun y => Real.log (u y) + χ y * fluxFrameRatio F (a y)
  have hu' : ContDiffAt ℝ 1 u x := hu.of_le (by decide)
  have hZ : ContDiffAt ℝ 1 Z x := (hu'.log hu₀.ne').add (hχ.mul hb)
  have hrep : Y =ᶠ[𝓝[S] x] Z := by
    filter_upwards [heq,hχ',he,hbe,
      (hu.continuousAt.eventually (lt_mem_nhds hu₀)).filter_mono nhdsWithin_le_nhds]
      with y h₁ h₂ h₃ h₄ h₅
    change 0 < u y at h₅
    change Real.log (s y * Real.exp (fluxCoreWeight S P d k y *
      fluxIntrinsicRatio F S y (fluxDirection S s y))) = _
    rw [h₁,h₂,← h₃,h₄,Real.log_mul h₅.ne' (Real.exp_pos _).ne',Real.log_exp]
  have hgr := flux_branch_gradient_continuous hs hx.1 hZ hrep
  refine ⟨hpos,hu.continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem heq hx.1,
    hgr,hP hgr,?_⟩
  have hr := (hc.div hu.continuousAt.continuousWithinAt hu₀.ne').smul
    hv.continuousAt.continuousWithinAt
  refine hr.congr_of_eventuallyEq_of_mem ?_ hx.1
  filter_upwards [heq,he] with y hy hy'
  change (fluxRadialA F S y (e y) / s y) • e y = (fluxRadialA F S y (v y) / u y) • v y
  rw [hy,show v y = e y from hy']

theorem flux_radius_continuous {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hK : K ⊆ ball (0:E3) (1/4)) (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {θ t : ℝ} (hθ : θ ∈ Ioc (-π) π) (ht : t ∈ Ioo 0 (T p θ)) :
    let s := fluxRadius S P d k
    let x := (A p (t,θ)).1
    let e := fluxDirection S s
    let Y := fun y => Real.log (fluxAdjustedRadius F S P d k y)
    ContinuousWithinAt (fun y => fluxIntrinsicTensor F S y (gapBaseGradient S Y y)) S x ∧
      ContinuousWithinAt (fun y => (fluxRadialA F S y (e y) / s y) • e y) S x := by
  exact (flux_radius_branch_fields hl hh hf hell hs hd hk hK hsel hp hθ ht).2.2.2

end RemovableSingularityLean.IntrinsicFlux
