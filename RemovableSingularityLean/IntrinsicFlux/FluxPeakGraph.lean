/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPeakLinear
public import RemovableSingularityLean.IntrinsicFlux.FluxPeakSource
import RemovableSingularityLean.IntrinsicFlux.FluxPatchCoefficients
import RemovableSingularityLean.IntrinsicFlux.FluxScalePatch
import RemovableSingularityLean.LocalGeometry.GBJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hessian lower disks on stationary patches

§5. The projection of a high-curvature piece need not be
centered at the original point. Fix the fraction of the selected disk
before choosing the integrand rescaling, graph or test.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology LocalGeometry RemovalCriteria OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ

local notation "U" => ball (0 : E3) 1
local notation "W" => Set.prod (closedBall (0 : E3) (1 / 2))
  (closedBall (0 : E3) 2 ⊓ Set.ofPred (fun z : E3 => 1 ≤ ‖z‖))

theorem flux_peak_graph {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧
    ∀ {c : E3} {τ : ℝ}, ‖c‖ + |τ| / 2 ≤ 1 / 2 →
    ∀ {S : Set E3}, embedded_surface S → massStationary (fun y : E3 => F (c + τ • y)) S →
    ∀ {q n : E3} {t R : ℝ} {i : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ},
    0 < R → R ≤ 1 → 0 < t → t < 1 / 4 → ‖n‖ = 1 →
    (∀ w, ⟪n,w⟫ = 0 ↔ ∃ z, i z = w) →
    (∀ y ∈ ball 0 R, ContDiffAt ℝ 2 u y) →
    (∀ y ∈ ball 0 R, ‖D u y‖ ≤ 1) →
    (∀ y ∈ ball 0 R, ‖D (D u) y‖ ≤ 54) →
    (∀ y ∈ ball 0 R, ‖i y + u y • n‖ ≤ 1) →
    (∀ y ∈ ball 0 R, ‖q + t • (i y + u y • n)‖ ≤ 1 / 2) →
    (let g := fun y => q + t • (i y + u y • n)
     ∀ y ∈ ball 0 R, g y ∈ S ∧ g '' ball 0 R ∈ 𝓝[S] (g y)) →
    t ≤ ‖D (D u) 0‖ →
    ∃ (x : Plane) (r : ℝ), 0 < r ∧ r ≤ R ∧
      R * ‖D (D u) 0‖ ≤ 4 * (r * ‖D (D u) x‖) ∧
      ∀ y ∈ ball x (a*r), y ∈ ball 0 R ∧ ‖D (D u) x‖ / 2 ≤ ‖D (D u) y‖ := by
  obtain ⟨M,hM,hpatch⟩ := flux_patch_coefficients hf
  have hK : 2 ≤ M * (3+54) := by linarith only [hM]
  obtain ⟨a,ha,ha',hlin⟩ := flux_peak_linear (show 0 < l/48 by positivity) hK
  refine ⟨a,ha,ha',?_⟩
  intro c τ hτ S hs hstat q n t R i u hR hR' ht ht' hn hi hc hd hH hg hp hS hu
  let G := fun y : E3 => F (c + τ • y)
  obtain ⟨hb',hh',hf',hell'⟩ := flux_scale_inputs hb hh hf hell hτ
  obtain ⟨hsize,hlip⟩ := hpatch hτ
  have hi' (w) : ⟪n,i w⟫ = 0 := (hi _).mpr ⟨w,rfl⟩
  obtain ⟨_,_,hcoef⟩ := graphbound_coefficients (F := G) hl (show (0:ℝ) ≤ 54 by norm_num)
    hM hh' hf' hsize hlip hell'
  obtain ⟨hsym,hell₀,hA,_⟩ := hcoef q n t R i u ht (ht'.le.trans (by norm_num)) hn hi' hc
    (fun y hy => (hd y hy).trans (by norm_num)) hH hp
  have hsrc := flux_peak_source (F := G) (q := q) hM (fun z hz w hw => (hlip z hz w hw).2)
    ht ht' hn hi hc hd hH hg hp
  have heq := higher_graph_equation (F := G) (q := q) hl hb' hh' hf' hs hstat ht hn hi' hc
    (fun y hy => mem_ball_zero_iff.mpr ((hp y hy).trans_lt (by norm_num))) hS
  exact hlin hR hR' ht _ _ u hc hsym hell₀ hA hsrc heq hu

end RemovableSingularityLean.IntrinsicFlux
