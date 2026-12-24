/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandTerminalTerm
public import RemovableSingularityLean.Weights.BandRadialProjection
public import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
public import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute bound per terminal contribution

§6. The radial part adds at most one to the bound on
the scaled gradient. The resulting coefficient multiplies the
actual one-sided drop at the final length.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {s : Finset ℝ} {m k : ℝ → ℝ} {L J θ T d A D : ℝ}
variable {P : Bilin} {Y : ℝ → E3} {y : ℝ} {C : ℝ}
variable {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3}
  {p n : E3 → E3} {a : ℝ → E3 → ℝ} {W : E3 → ℝ}

theorem band_terminal_bound (hS : embedded_surface S)
    (hx : x ∈ countDomain S M δ (i+1)) (hf : bandFrame S M δ i x p n s a)
    (hD : 0 ≤ D) (hP : ∀ v w, |P v w| ≤ D * ‖v‖ * ‖w‖)
    (hY : ∀ z ∈ s, z ≠ 0 →
      relativeCurvatureRadius S x * ‖bandRaise x (bandHeightForm p a x z)‖ ≤ A)
    (hy : y ∈ terminalAtoms s 0 T) (hn : 0 ≤ terminalDrop s m k θ T 0 y) :
    let d := relativeCurvatureRadius S x
    let Y := fun z => bandRaise x (bandHeightForm p a x z)
    |bandTerminalTerm P Y a x s m k θ T y| ≤
      (2 * D * A * (A+1) / d^2) * terminalDrop s m k θ T 0 y := by
  intro d Y
  let v := (if 0 < y then 1 else -1 : ℝ) • (terminalDrop s m k θ T 0 y • Y y)
  let w := bandRaise x (fderiv ℝ (bandTerminalBias a T y) x)
  obtain ⟨hy',hne,_⟩ := mem_terminalAtoms.mp hy
  have hr : 0 < ‖x‖ := hx.1.2.1
  have hd : 0 < d := div_pos (cappedRadius_pos hS (by positivity) hx.1.1) hr
  have hd' : d ≤ 1 := (div_le_iff₀ hr).mpr
    ((cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖ / 100) S x).trans (by linarith only [hr]))
  have hrad : ‖bandR S x‖ ≤ 1 := by
    rw [band_radial_projection hS hx.1.1 hr]
    exact (tube_proj_le (norm_gapBaseNormal hS hx.1.1) _).trans_eq (by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hr.ne'])
  have ha : d * ‖Y y‖ ≤ A := hY _ hy' hne
  have hA := (mul_nonneg hd.le (norm_nonneg _)).trans ha
  have hw : d * ‖w‖ ≤ A+1 := by
    have H := (band_terminal_speed hS hr hf hy).trans (norm_sub_le _ _)
    refine (mul_le_mul_of_nonneg_left H hd.le).trans ?_
    rw [mul_add]
    exact add_le_add ha ((mul_le_of_le_one_right hd.le hrad).trans hd')
  have hv : ‖v‖ = terminalDrop s m k θ T 0 y * ‖Y y‖ := by
    unfold v
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hn]
    split <;> simp
  change |-2 * P v w| ≤ _
  rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left (hP v w) zero_le_two).trans ?_
  rw [hv,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have he := mul_le_mul ha hw (by positivity) hA
  have H := mul_le_mul_of_nonneg_left he
    (show 0 ≤ 2 * D * terminalDrop s m k θ T 0 y by positivity)
  linarith only [H]

end RemovableSingularityLean.Weights
