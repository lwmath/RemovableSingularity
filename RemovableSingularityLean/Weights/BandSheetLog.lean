/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLogHeight
public import RemovableSingularityLean.OneSidedCurvature.TubeBandRegular
import Mathlib.Tactic.Positivity

/-!
# Logarithmic derivative on the actual lifted wall

§6. Apply the linear normal
height bound on the same pair of graphs that carries the hit.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

open InnerProductSpace
local notation "Form" => E3 →L[ℝ] ℝ

open NormedSpace
variable {S : Set E3} {p n : E3 → E3} {x e : E3} {b t ε : ℝ} {a : ℝ → E3 → ℝ} {y L : ℝ}

theorem band_sheet_log (hp : ContDiffAt ℝ 1 p x) (hn : ContDiffAt ℝ 1 n x)
    (h0 : 0 < ‖p x‖) (ha : ContinuousAt (a y) x)
    (hm : ∀ᶠ z in 𝓝 x, bandPoint (p z) (n z) (a y z) ∈ S)
    (hs : embedded_surface S) (hmem : ∀ᶠ z in 𝓝 x, p z ∈ S)
    (hsign : ∀ᶠ z in 𝓝 x, gapBaseNormal S (p z) (p z) = n z ∨
      gapBaseNormal S (p z) (p z) = -n z)
    (hpx : p x = x) (hpd : ‖fderiv ℝ p x‖ ≤ 1) (hb : 0 < b)
    (he : e = n x ∨ e = -n x) (hy : t • e = (a y x * ‖p x‖) • n x)
    (hb' : b = cappedRadius S (‖x‖ / 100) x / 16384)
    {C P γ : ℝ} (hL : 0 < L)
    (h : tubeSheetLift S x e b t C L P γ ε) :
    relativeCurvatureRadius S x * ‖bandRaise x (bandHeightForm p a x y)‖ ≤ 16384 * L := by
  obtain ⟨j,u,v,H,hunit,hj,hu,hv,hu0,hdu,hv0,_,_,_,hbound,_,hh0,_,_,_,_,_,_,_,_,hl⟩ := h
  have hd : (0 : Plane) ∈ ball 0 (1/2) := mem_ball_self (by norm_num)
  obtain ⟨_,_,_,_,_,hh,hpos,_⟩ := hl 0 hd
  obtain ⟨q,hq,hc,hqd,heq⟩ := band_height_match hp hn h0 ha hm hs hmem hsign hpx hpd hb
    he hy hu hv hunit hj hu0 hdu hv0 hh0 hh.continuousAt (by
      filter_upwards [isOpen_ball.mem_nhds hd] with w hw
      obtain ⟨_,_,_,_,_,_,h₁,_,_,_,_,_,h₂,h₃⟩ := hl w hw
      exact ⟨h₁,h₂,h₃⟩)
  exact band_log_height (by rwa [hpx] at h0) hb hb' hL hpos (hh.differentiableAt one_ne_zero)
    (hbound.1 0 hd) hq hc hqd heq

end RemovableSingularityLean.Weights
