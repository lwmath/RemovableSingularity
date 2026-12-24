/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandScale
public import RemovableSingularityLean.Weights.BandWindow
public import RemovableSingularityLean.OneSidedCurvature.MassAnnulusRadius
public import RemovableSingularityLean.OneSidedCurvature.TubeBandFixedHeight
import RemovableSingularityLean.OneSidedCurvature.TubeAmbientRatios
import Mathlib.Tactic.Linarith

/-!
# Neighboring sheets in the logarithmic band

§6. Fix the comparison constants before the
iteration scales. The radius ratios hold for arbitrary close points.
On the normal line one additionally obtains the positive graph with
uniform comparison and small slope. Higher derivative estimates
are separate from this assertion.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory Bundle Manifold LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace ContDiff Manifold Bundle ENNReal

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) 1
local notation "P₀" => (B \ {(0 : E3)})
local notation "μ" => surfaceMeasure E3

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

/-- The two ratio estimates and the positive normal graph on a fixed disk. -/
@[expose] def bandNeighbors (T : Set E3) : Prop :=
  ∃ C H : ℝ, 1 ≤ C ∧ 0 ≤ H ∧
  ∀ δ : ℝ, 0 < δ → ∀ C₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℝ in atTop,
    let L := δ * M
    ∀ x ∈ T ∩ initialBand M 0,
    let r := ‖x‖
    let s := cappedRadius T (r / 100) x
    (bandCutoff L / 40 ≤ relativeCurvatureRadius T x →
      ∀ y ∈ T, ‖y - x‖ ≤ C₀ * bandIntermediate L * r →
        |‖y‖ / r - 1| ≤ ε ∧ |cappedRadius T (‖y‖ / 100) y / s - 1| ≤ ε) ∧
    (bandCutoff L / 20 ≤ relativeCurvatureRadius T x →
      ∀ n : E3, n = gapBaseNormal T x x ∨ n = -gapBaseNormal T x x →
      ∀ t : ℝ, 0 < t → t ≤ C₀ * bandIntermediate L * r → x + t • n ∈ T →
        tubeFixedHeight T x n (s / 16384) t C H ε)

theorem band_neighbors (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : K ⊆ e.target)
    {T k : Set E3} (hk : IsCompact k) (hsub : k ⊆ K) (hfin : μ (T ∩ k) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k)
    (hs : embedded_surface T) (hp : proper_in T P₀)
    (hstat : stationary (fun y n => chartIntegrand e G (y,n)) T P₀)
    (hstable : stable (fun y n => chartIntegrand e G (y,n)) T P₀) :
    bandNeighbors T := by
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hi := contMDiffOn_symm_of_mem_maximalAtlas he
  obtain ⟨C,H,hC,hH,h⟩ := tube_band_fixed_height hN hW hc hi hG hk (hsub.trans htarget)
  refine ⟨C,H,hC,hH,?_⟩
  intro δ hδ C₀ ε hε
  have hab : (1 / 1000 : ℝ) < 1 / 20 := by norm_num
  have hratio := tube_ambient_ratios hN hW hc hi hG hk (hsub.trans htarget) hab hδ
    hfin hs hp hstat hstable C₀ ε hε
  filter_upwards [hball,hratio,h hab hδ hfin hs hp hstat hstable C₀ ε hε] with M hm hr hg
  intro L x hx r s
  have hl : -Real.log ‖x‖ ≤ 3 * M / 2 := by
    have H' := hx.2.2.2
    rw [add_zero] at H'
    exact H'.le
  exact ⟨fun hcut => hr x hx.1 hx.2.1 hl hcut (hm x hx.2),
    fun hcut => hg x hx.1 hx.2.1 hl hcut (hm x hx.2)⟩

end RemovableSingularityLean.Weights
