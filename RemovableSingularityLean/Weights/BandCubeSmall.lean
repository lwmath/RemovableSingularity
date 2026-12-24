/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Admissible tilt at every point of the selected cubes

§6. The enlargement and both comparison constants are
fixed before M. A common upper bound for the chart radius works for
all centers with the indicated cutoff and all choices of grid shifts.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real Filter LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Topology RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem band_cube_small {d B C K : ℝ} (hd : 0 < d) (hB : 1 ≤ B) :
    ∀ᶠ M : ℝ in atTop,
    let p := bandIntermediate (d*M)
    let L := 8*B*(2*exp 1*p)
    let ρ := 16384*L / bandCutoff (d*M)
    let ε := K*ρ
    0 < ρ ∧ 2*exp 1*p ≤ 1/2 ∧ ε^2 ≤ ρ ∧ C*ε^2 ≤ 1/8 ∧
      8*C*ε^2 + 4*exp 1*p ≤ 1/4 := by
  obtain ⟨hl,_,hp⟩ := band_scale_limits (δ' := 0) (c := 0) hd zero_lt_one
    (by norm_num : (1:ℝ)/2 < 1) (by norm_num) (by norm_num)
  have ht : Tendsto (fun M => bandIntermediate (d*M)) atTop (𝓝 0) := by simpa using hp
  let r := fun M => 16384*(8*B*(2*exp 1*bandIntermediate (d*M))) / bandCutoff (d*M)
  have hr : Tendsto r atTop (𝓝 0) := by
    have H := hl.const_mul (16384*(8*B*(2*exp 1)))
    rw [mul_zero] at H
    exact H.congr fun M => by unfold r;ring
  have he := (hr.const_mul K).pow 2
  have hu := (he.const_mul (8*C)).add (ht.const_mul (4*exp 1))
  have hv := he.const_mul C
  have hw := hr.const_mul (K^2)
  have hx := ht.const_mul (2*exp 1)
  norm_num at hu hv hw hx
  filter_upwards [hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    hv.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8)),
    hw.eventually (gt_mem_nhds zero_lt_one),
    hx.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with M h₁ h₂ h₃ h₄
  intro p L ρ ε
  have hr' : 0 < ρ := by
    have h := zero_lt_one.trans_le hB
    unfold ρ L p
    rw [band_intermediate,bandCutoff]
    positivity
  refine ⟨hr',h₄.le,?_,h₂.le,h₁.le⟩
  have H := mul_le_mul_of_nonneg_right h₃.le hr'.le
  change K^2*ρ*ρ ≤ 1*ρ at H
  unfold ε
  linarith only [H]

theorem band_cube_small_window {S : Set E3} {c e : E3} {p t a b B : ℝ}
    {u : Fin 3 → ℝ} {j : Plane →ₗᵢ[ℝ] E3} {y : Plane}
    (hc : 0 < ‖c‖) (hp : 0 < p) (hB : 1 ≤ B)
    (hj : ∀ l, ⟪e,l⟫ = 0 ↔ ∃ z, j z = l)
    (ha : a = cappedRadius S (‖c‖/100) c / 16384)
    (hx : bandCube p t u (c + a • (j y + b • e)) = bandCube p t u c)
    {l : ℝ} (hl : 0 < l) (hcut : l ≤ relativeCurvatureRadius S c) :
    let L := 8*B*(2*exp 1*p)
    let ρ := 16384*L/l
    L*‖c‖/a ≤ ρ ∧ ‖y‖ ≤ ρ := by
  intro L ρ
  have hs : l * ‖c‖ ≤ 16384*a := by
    rw [ha, mul_div_cancel₀ _ (by norm_num : (16384:ℝ) ≠ 0)]
    exact (le_div_iff₀ hc).mp hcut
  have ha' : 0 < a := by linarith only [hs,mul_pos hl hc]
  have hL : 0 < L := by
    have h := zero_lt_one.trans_le hB
    unfold L
    positivity
  have H : L*‖c‖/a ≤ ρ := by
    unfold ρ
    rw [div_le_div_iff₀ ha' hl]
    linarith only [mul_le_mul_of_nonneg_left hs hL.le]
  refine ⟨H,le_trans ((le_div_iff₀ ha').mpr ?_) H⟩
  have hy : ‖y‖ ≤ ‖j y + b • e‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_add_sq_real,j.norm_map,
      real_inner_smul_right,real_inner_comm e,(hj _).mpr ⟨y,rfl⟩,mul_zero,mul_zero,add_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h := band_cube_diameter hp hc hx
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha'.le] at h
  have H' := (mul_le_mul_of_nonneg_left hy ha'.le).trans h
  rw [mul_comm ‖y‖]
  refine H'.trans (mul_le_mul_of_nonneg_right ?_ hc.le)
  exact le_mul_of_one_le_left (by positivity) (by linarith only [hB])

end RemovableSingularityLean.Weights
