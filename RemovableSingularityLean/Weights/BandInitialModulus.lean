/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandInitialProjection
public import RemovableSingularityLean.Weights.BandInitialSlope
public import RemovableSingularityLean.Weights.BandPathPrevious
public import RemovableSingularityLean.Weights.BandRadialChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Hölder induction base on arbitrary short surface paths
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

variable {X : ℝ → E3} {v : E3} {t θ B ℓ : ℝ} {W : E3 → ℝ}
local notation "I" => Set.Icc (0:ℝ) 1

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "r₀" => cappedRadius S (‖X 0‖ / 100) (X 0)

theorem band_initial_radial (hs : embedded_surface S) (hp : proper_in S P₀)
    (hX : MapsTo X I S) (hd : DifferentiableOn ℝ X I) (hℓ : 0 ≤ ℓ) (hu : ℓ ≤ 1/2)
    (hv : ∀ t ∈ I, ‖derivWithin X I t‖ ≤ ℓ * r₀)
    (hx : 0 < ‖X 0‖) (hy : 0 < ‖X 1‖) (hxy : ‖X 0 - X 1‖ ≤ ℓ * ‖X 0‖) :
    ‖bandR S (X 0) - bandR S (X 1)‖ ≤ 6 * ℓ := by
  have hz := hX (left_mem_Icc.mpr zero_le_one)
  have ho := hX (right_mem_Icc.mpr zero_le_one)
  let P := svProj (gapBaseNormal S (X 0) (X 0))
  let v := ‖X 1‖⁻¹ • X 1
  have hunit : ‖v‖ = 1 := by
    rw [show v = ‖X 1‖⁻¹ • X 1 from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hy.ne']
  have hb := band_initial_projection hs hp hX hd hℓ hu hv hunit
  rw [band_radial_projection hs hz hx,band_radial_projection hs ho hy]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P v) _).trans ?_
  rw [show 6*ℓ = 2*ℓ + 4*ℓ by ring]
  refine add_le_add ?_ hb
  unfold P
  rw [← map_sub]
  refine (tube_proj_le (norm_gapBaseNormal hs hz) _).trans ?_
  apply (mul_le_mul_iff_right₀ hx).mp
  exact (band_unit_change hx hy).trans (by linarith only [hxy])

private theorem band_initial_cost {α ε a b : ℝ} {u w : E3}
    (hA : |a| ≤ |α| + |ε|) (hΔ : |a-b| ≤ |ε| * (4*ℓ)) (hR : ‖u-w‖ ≤ 6*ℓ)
    (hw : ‖w‖ ≤ 1) : ‖a • u - b • w‖ ≤ (6*|α|+10*|ε|)*ℓ := by
  rw [show a • u - b • w = a • (u-w) + (a-b) • w by module]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul hA hR (norm_nonneg _) (by positivity))
    ((mul_le_of_le_one_right (abs_nonneg _) hw).trans hΔ)).trans_eq (by ring)

theorem band_initial_modulus (hs : embedded_surface S) (hp : proper_in S P₀)
    {α ε γ : ℝ} (hm : 0 < initialMass S α ε M) (hγ : γ ≤ 1) (δ : ℕ → ℝ) :
    bandPathModulus S (countDomain S M δ 0) (bandZ S (initialWeight S α ε M) 0)
      γ (1/2) (6*|α|+10*|ε|) := by
  intro X hu hd ℓ hℓ h₁ hv
  have hX : MapsTo X I S := fun _ h => (hu h).1.1
  have hz := hu (left_mem_Icc.mpr zero_le_one)
  have ho := hu (right_mem_Icc.mpr zero_le_one)
  have hx : 0 < ‖X 0‖ := hz.1.2.1
  have hy : 0 < ‖X 1‖ := ho.1.2.1
  have hr : cappedRadius S (‖X 0‖ / 100) (X 0) ≤ ‖X 0‖ :=
    (cappedRadius_le_cap (by positivity : 0 ≤ ‖X 0‖ / 100) S (X 0)).trans (by linarith only [hx])
  have hd' : relativeCurvatureRadius S (X 0) ≤ 1 := (div_le_one hx).mpr hr
  have hxy := (band_path_radii hp hX hd hℓ.le h₁ hv (right_mem_Icc.mpr zero_le_one)).1.trans
    (mul_le_mul_of_nonneg_left hr hℓ.le)
  have hR := band_initial_radial hs hp hX hd hℓ.le h₁ hv hx hy hxy
  let r := fun x => logRadius x - M
  let b := fun x => r x / √(1+(r x)^2)
  let A := fun x => α + ε * b x
  have he (y) (h : y ∈ countDomain S M δ 0) :
      bandZ S (initialWeight S α ε M) 0 y = A y • bandR S y := by
    rw [bandZ,zero_smul,sub_zero,initial_gradient_eq hs h.1.1 (norm_pos_iff.mp h.1.2.1) hm,
      smul_comm ‖y‖]
    rfl
  have hA : |A (X 0)| ≤ |α| + |ε| := by
    have hh : |b (X 0)| ≤ 1 := by
      unfold b
      rw [abs_div,abs_of_nonneg (sqrt_nonneg _),div_le_one (by positivity)]
      exact le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_left zero_le_one)
    unfold A
    refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hh
  have hΔ : |A (X 0) - A (X 1)| ≤ |ε| * (4*ℓ) := by
    unfold A b
    rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left ((band_initial_slope (r (X 0)) (r (X 1))).trans
      (by unfold r; linarith only [band_initial_log (M := M) hx hy hℓ.le h₁ hxy])) (abs_nonneg _)
  have hl : ℓ ≤ ℓ^γ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hℓ
      (show ℓ ≤ 1 by linarith) hγ
  rw [he _ hz,he _ ho]
  refine (mul_le_of_le_one_left (norm_nonneg _) hd').trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 6*|α|+10*|ε|)))
  exact band_initial_cost hA hΔ hR (initial_radial_le hs ho.1.1 (norm_pos_iff.mp hy))


end RemovableSingularityLean.Weights
