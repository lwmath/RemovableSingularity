/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeSmall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common smallness and radius bounds for a cube

§6. The chart enlargement, PDE constants and the desired
accuracy are fixed before the band parameter tends to infinity. The
normal and the signed height of every hit have the same small bound.
Their product controls the displacement inside the target sheet.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Real Filter LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Topology RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

theorem band_cube_tilt_scale {d B C K A ξ ℓ : ℝ} (hd : 0 < d) (hB : 1 ≤ B)
    (hξ : 0 < ξ) (hℓ : 0 < ℓ) :
    ∀ᶠ M : ℝ in atTop,
    let p := bandIntermediate (d*M)
    let L := 8*B*(2*exp 1*p)
    let ρ := 16384*L / bandCutoff (d*M)
    let ε := K*ρ
    let q := 4*(C*ε^2)
    0 < p ∧ 0 < ρ ∧ 2*exp 1*p ≤ 1/2 ∧ 2*exp 1*p < ξ ∧
      ε^2 ≤ ρ ∧ ρ ≤ ℓ ∧ C*ε^2 ≤ 1/8 ∧
      2*q + 4*exp 1*p ≤ 1/4 ∧ 2*q + 4*exp 1*p ≤ ξ ∧
      2*ε < ξ ∧ 2*((54+2*A)*ρ) < ξ ∧ ((54+2*A)*ρ)^2 ≤ ξ := by
  obtain ⟨hl,_,hp⟩ := band_scale_limits (δ' := 0) (c := 0) hd zero_lt_one
    (by norm_num : (1:ℝ)/2 < 1) (by norm_num) (by norm_num)
  have ht : Tendsto (fun M => bandIntermediate (d*M)) atTop (𝓝 0) := by simpa using hp
  let r := fun M => 16384*(8*B*(2*exp 1*bandIntermediate (d*M))) / bandCutoff (d*M)
  have hr : Tendsto r atTop (𝓝 0) := by
    have H := hl.const_mul (16384*(8*B*(2*exp 1)))
    rw [mul_zero] at H
    exact H.congr fun M => by unfold r;ring
  have he := hr.const_mul K
  have hu := ((((he.pow 2).const_mul C).const_mul 4).const_mul 2).add (ht.const_mul (4*exp 1))
  have hv := (hr.const_mul (54+2*A)).const_mul 2
  have hw := (hr.const_mul (54+2*A)).pow 2
  have hx := ht.const_mul (2*exp 1)
  have hz := he.const_mul 2
  simp only [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at hu hv hw hx hz
  filter_upwards [band_cube_small (K := K) (C := C) hd hB,
    hr.eventually (gt_mem_nhds hℓ),hu.eventually (gt_mem_nhds hξ),
    hv.eventually (gt_mem_nhds hξ),hw.eventually (gt_mem_nhds hξ),
    hx.eventually (gt_mem_nhds hξ),hz.eventually (gt_mem_nhds hξ)] with M h hr' hu' hv' hw' hx' hz'
  intro p L ρ ε q
  exact ⟨by unfold p;rw [band_intermediate];exact exp_pos _,h.1,h.2.1,hx',h.2.2.1,hr'.le,
    h.2.2.2.1,by unfold q;linarith only [h.2.2.2.2],hu'.le,hz',hv',hw'.le⟩

private theorem band_cube_tilt_radius {S : Set E3} {c x : E3} (hc : 0 < ‖c‖)
    (hs : 0 < cappedRadius S (‖c‖/100) c)
    (hr : |‖x‖/‖c‖ - 1| ≤ 1/8)
    (hR : |cappedRadius S (‖x‖/100) x / cappedRadius S (‖c‖/100) c - 1| ≤ 1/8) :
    0 < ‖x‖ ∧ cappedRadius S (‖c‖/100) c / 2 ≤ cappedRadius S (‖x‖/100) x ∧
      3/4 * relativeCurvatureRadius S c ≤ relativeCurvatureRadius S x ∧
      relativeCurvatureRadius S x ≤ 4/3 * relativeCurvatureRadius S c := by
  let s := cappedRadius S (‖c‖/100) c
  let t := cappedRadius S (‖x‖/100) x
  have h₁ : 7/8 * ‖c‖ ≤ ‖x‖ := (le_div_iff₀ hc).mp (by linarith only [abs_le.mp hr])
  have h₂ : ‖x‖ ≤ 9/8 * ‖c‖ := (div_le_iff₀ hc).mp (by linarith only [abs_le.mp hr])
  have h₃ : 7/8 * s ≤ t := (le_div_iff₀ hs).mp (by linarith only [abs_le.mp hR])
  have h₄ : t ≤ 9/8 * s := (div_le_iff₀ hs).mp (by linarith only [abs_le.mp hR])
  have hx : 0 < ‖x‖ := by linarith only [hc,h₁]
  have hsc : 0 < s*‖c‖ := mul_pos hs hc
  change 0 < ‖x‖ ∧ s/2 ≤ t ∧ 3/4*(s/‖c‖) ≤ t/‖x‖ ∧ t/‖x‖ ≤ 4/3*(s/‖c‖)
  refine ⟨hx,by linarith only [h₃,show 0 < s from hs],?_,?_⟩
  · rw [← mul_div_assoc,div_le_div_iff₀ hc hx]
    linarith only [hsc,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ s from hs.le),
      mul_le_mul_of_nonneg_right h₃ hc.le]
  rw [← mul_div_assoc,div_le_div_iff₀ hx hc]
  linarith only [hsc,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ s from hs.le),
    mul_le_mul_of_nonneg_right h₄ hc.le]

theorem band_cube_tilt_near {S : Set E3} (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) {d ξ : ℝ} (hd : 0 < d) (hξ : 0 < ξ) :
    ∀ᶠ M : ℝ in atTop, ∀ {t : ℝ} {u : Fin 3 → ℝ} {c : E3}, c ∈ S ∩ initialBand M 0 →
      bandCutoff (d*M) ≤ relativeCurvatureRadius S c →
      let p := bandIntermediate (d*M)
      ∀ x ∈ S, bandCube p t u x = bandCube p t u c →
        0 < ‖x‖ ∧ ‖x-c‖ < ξ ∧
        cappedRadius S (‖c‖/100) c / 2 ≤ cappedRadius S (‖x‖/100) x ∧
        3/4 * relativeCurvatureRadius S c ≤ relativeCurvatureRadius S x ∧
        relativeCurvatureRadius S x ≤ 4/3 * relativeCurvatureRadius S c := by
  obtain ⟨_,_,_,_,H⟩ := h
  filter_upwards [H d hd (2*exp 1) (1/8) (by norm_num),
    band_cube_tilt_scale (B := 1) (K := 1) (C := 1) (A := 1) hd le_rfl hξ hξ]
    with M hm hM
  intro t u c hc hcut p x hx heq
  have hdiam := band_cube_diameter hM.1 hc.2.1 heq
  have h₀ : 0 < bandCutoff (d*M) := exp_pos _
  obtain ⟨hr,hR⟩ := (hm c hc).1 (by linarith only [h₀,hcut]) x hx hdiam
  have hc' : ‖c‖ ≤ 1 := (mem_ball_zero_iff.mp (hp.1 hc.1).1).le
  obtain ⟨hx',hcomp⟩ := band_cube_tilt_radius hc.2.1
    (cappedRadius_pos hs (by have := hc.2.1;positivity) hc.1) hr hR
  exact ⟨hx',hdiam.trans_lt (lt_of_le_of_lt (mul_le_of_le_one_right
    (by have := hM.1;positivity) hc') hM.2.2.2.1),hcomp⟩

theorem band_cube_tilt_shift {a ℓ r ε τ : ℝ} {w : Plane}
    (ha : 0 < a) (hε : ε^2 ≤ ℓ) (hw : ‖w‖ ≤ ε) (hτ : |τ| ≤ ε)
    (hr : 16384*a/2 ≤ r) : 3*a*(|τ| * ‖w‖) ≤ ℓ*r := by
  have h₀ := (norm_nonneg w).trans hw
  have h₁ : |τ| * ‖w‖ ≤ ℓ := by
    rw [sq] at hε
    exact (mul_le_mul hτ hw (norm_nonneg _) h₀).trans hε
  rw [mul_comm ℓ]
  exact mul_le_mul (by linarith only [hr,ha]) h₁ (by positivity)
    (by linarith only [hr,ha])

end RemovableSingularityLean.Weights
