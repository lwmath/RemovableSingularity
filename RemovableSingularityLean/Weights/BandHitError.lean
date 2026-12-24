/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandProjectedError
public import RemovableSingularityLean.Weights.BandRadialError
public import RemovableSingularityLean.Weights.BandHit
import Mathlib.Tactic.Module

/-!
# Error between the transported logarithmic gradient and the projection

§6. Split the hit gradient into its radial and Z terms
at the hit radius. Compare both at the center radius.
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
variable {S : Set E3} {p n : E3 → E3} {x e : E3} {b t ε : ℝ} {a : E3 → ℝ}

theorem band_hit_error {f : E3 → E3} (hs : embedded_surface S)
    (hx : x ∈ S) (hr : 0 < ‖x‖) (hy : 0 < ‖f x‖)
    (hp : DifferentiableAt ℝ f x) (hm : ∀ᶠ z in 𝓝 x, f z ∈ S)
    (hε : 0 < ε) (he : ε ≤ 1 / 2) (hd : ‖f x - x‖ ≤ ε * ‖x‖)
    (hQ : ‖fderiv ℝ f x - svProj (gapBaseNormal S x x)‖ ≤ ε)
    (W : E3 → ℝ) (θ : ℝ) :
    ‖bandRaise x (bandHitForm S W f x) - θ • bandR S x -
      svProj (gapBaseNormal S x x) (bandZ S W θ (f x))‖ ≤
      4 * ε * ‖bandZ S W θ (f x)‖ + |θ| * (10 * ε) := by
  let y := f x
  let Z := bandZ S W θ y
  let Q := fderiv ℝ f x
  let P := svProj (gapBaseNormal S x x)
  let A := (innerSL ℝ (‖y‖⁻¹ • Z)).comp Q
  let B := (innerSL ℝ ((‖y‖ ^ 2)⁻¹ • y)).comp Q
  have hA := band_projected_error (Z := Z) (norm_gapBaseNormal hs hx) hr hy hε he hd hQ
  have hB := band_radial_error hs hx hr hy hε he hd hQ
  have hy' : ‖y‖ ≠ 0 := hy.ne'
  have hv : gapBaseGradient S (fun z => log (W z)) y =
      ‖y‖⁻¹ • Z + θ • gapBaseGradient S (fun z => log ‖z‖) y := by
    simp only [Z,bandZ,bandR,smul_sub,smul_comm ‖y‖⁻¹ θ,inv_smul_smul₀ hy',sub_add_cancel]
  have hsplit : bandHitForm S W f x = A + θ • B := by
    unfold B
    dsimp only [y,Q]
    rw [← band_radial_pullback hs hp hm hy]
    ext v
    change ⟪gapBaseGradient S (fun z => log (W z)) y,Q v⟫ =
      ⟪‖y‖⁻¹ • Z,Q v⟫ + θ * ⟪gapBaseGradient S (fun z => log ‖z‖) y,Q v⟫
    rw [hv,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  rw [hsplit,map_add,map_smul]
  have hh : bandRaise x A + θ • bandRaise x B - θ • bandR S x - P Z =
      (bandRaise x A - P Z) + θ • (bandRaise x B - bandR S x) := by module
  change ‖bandRaise x A + θ • bandRaise x B - θ • bandR S x - P Z‖ ≤ _
  rw [hh]
  refine (norm_add_le _ _).trans (add_le_add hA ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hB (abs_nonneg _)

end RemovableSingularityLean.Weights
