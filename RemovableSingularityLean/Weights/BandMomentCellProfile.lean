/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCellTaper
public import RemovableSingularityLean.Weights.BandPsi
public import RemovableSingularityLean.IntrinsicFlux.FluxCoreWeightSmooth
import RemovableSingularityLean.IntrinsicFlux.FluxRadiusCoefficients
import RemovableSingularityLean.IntrinsicFlux.FluxBranchSmooth
import RemovableSingularityLean.IntrinsicFlux.FluxRadiusRayData
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The adjusted scalar has a smooth representative on open rays

§7. The core cutoff and the incoming velocity are taken
from the same minimizing branch.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology LocalGeometry OneSidedCurvature IntrinsicFlux
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "Q" => ℝ × ℝ
local notation "I" => Icc (-π) π
local notation "Θ" => Ioc (-π) π
local notation "R" => cappedRadius

variable {S W V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

theorem band_moment_cell_profile {F : E3 → E3 → ℝ} {a : ℝ} (ha : 0 < a)
    (hh : ∀ y ∈ ball (0:E3) 1, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hF : ∀ y ∈ ball (0:E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ ball (0:E3) 1, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      a * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hK : K ⊆ ball (0:E3) (1/4)) (hsel : FluxTurnSelection S V K H d k P A T)
    {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) (η b : ℝ) :
    let ψ := bandPsi φ η b
    let s := fluxRadius S P d k
    let r := fluxAdjustedRadius F S P d k
    ∀ x, bandMomentCell S P V d k T A x →
      ∃ g : E3 → ℝ, ContDiffAt ℝ 1 g x ∧
        (fun y => ψ (r y) / ψ (s y) - 1) =ᶠ[𝓝[S] x] g := by
  intro ψ s r
  rintro _ ⟨p,hp,θ,hθ,t,ht,rfl⟩
  let x := (A p (t,θ)).1
  obtain ⟨hx,_,_,u,hu,_,hu',_⟩ := flux_ray_branch hs hd hk hsel hp hθ ht
  obtain ⟨_,hx',_,hpos,_⟩ := flux_radius_ray_data hs hd hk hK hsel hp hθ ht
  obtain ⟨g,hg⟩ := hs x hx.1
  obtain ⟨v,_,he,hv,ht',hp'⟩ := flux_branch_smooth hs hx.1 hu hu' hg
  have heq : s =ᶠ[𝓝[S] x] u := hu'.mono fun _ hy => hy.1
  have hu₀ : 0 < u x := hpos.trans_eq (heq.self_of_nhdsWithin hx.1)
  obtain ⟨χ,hχ,hχ'⟩ := flux_core_weight_smooth hs hd hk hsel hx.1 hu heq
  obtain ⟨hb,hbe,_⟩ := flux_radius_coefficients ha hh hF hell hs hx.1 hx' hg hv ht' hp'
  let m := fun y => ((y,gapLocalNormal g y),fluxOrientedFrame (gapLocalNormal g y) (v y))
  let Z := fun y => u y * exp (χ y * fluxFrameRatio F (m y))
  have h₁ : ContDiffAt ℝ 1 u x := hu.of_le (by decide)
  have h₂ : ContDiffAt ℝ 1 Z x := h₁.mul (hχ.mul hb).exp
  have hψ (w : ℝ) (hw : 0 < w) : ContDiffAt ℝ 1 ψ w :=
    ((band_psi_smooth hc η b).contDiffAt (isOpen_Ioi.mem_nhds hw)).of_le (by simp)
  refine ⟨fun y => ψ (Z y) / ψ (u y) - 1,?_,?_⟩
  · exact (((hψ _ (mul_pos hu₀ (exp_pos _))).comp x h₂).div
      ((hψ _ hu₀).comp x h₁) (exp_pos _).ne').sub contDiffAt_const
  filter_upwards [heq,hχ',he,hbe] with y h₁' h₂' h₃ h₄
  change ψ (s y * exp (fluxCoreWeight S P d k y *
    fluxIntrinsicRatio F S y (fluxDirection S s y))) / ψ (s y) - 1 = _
  rw [h₁',h₂',← h₃,h₄]

end RemovableSingularityLean.Weights
