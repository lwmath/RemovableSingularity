/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFoot
public import RemovableSingularityLean.Weights.BandLiftNorm
public import RemovableSingularityLean.Weights.BandTransverse
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The wall height agrees with each noncentral continuation

§6. Use the actual graph on the positive side
of a suitably signed axis. Transversality comes from the second
graph. The inverse coordinate loses one factor of the scale.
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

theorem band_height_match (hp : ContDiffAt ℝ 1 p x) (hn : ContDiffAt ℝ 1 n x)
    (h0 : 0 < ‖p x‖) (ha : ContinuousAt a x)
    (hm : ∀ᶠ z in 𝓝 x, bandPoint (p z) (n z) (a z) ∈ S)
    (hs : embedded_surface S) (hmem : ∀ᶠ z in 𝓝 x, p z ∈ S)
    (hsign : ∀ᶠ z in 𝓝 x, gapBaseNormal S (p z) (p z) = n z ∨
      gapBaseNormal S (p z) (p z) = -n z)
    (hpx : p x = x) (hpd : ‖fderiv ℝ p x‖ ≤ 1) (hb : 0 < b)
    (he : e = n x ∨ e = -n x) (hy : t • e = (a x * ‖p x‖) • n x)
    {j : Plane →ₗᵢ[ℝ] E3} {u v H : Plane → ℝ}
    (hu : tubeWallUnit S x e b j u) (hv : tubeWallUnit S x e b j v)
    (hunit : ‖e‖ = 1) (hj : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, j z = w)
    (hu0 : u 0 = 0) (hdu : fderiv ℝ u 0 = 0) (hv0 : v 0 = t / b)
    (hh0 : H 0 = t / b) (hh : ContinuousAt H 0)
    (hl : ∀ᶠ w in 𝓝 (0 : Plane),
      let g := x + b • (j w + u w • e)
      let N := normalize (e - j (gradient u w))
      0 < H w ∧ (N = gapBaseNormal S g g ∨ N = -gapBaseNormal S g g) ∧ g + (b * H w) • N ∈ S) :
    ∃ q : E3 → Plane, q x = 0 ∧ DifferentiableAt ℝ q x ∧ ‖fderiv ℝ q x‖ ≤ b⁻¹ ∧
      ∀ᶠ z in 𝓝 x, |a z| * ‖p z‖ = b * H (q z) := by
  obtain ⟨q,hq,hc,hd,hg⟩ := band_foot hb hj hu hu0 hpx hmem (hp.differentiableAt one_ne_zero) hpd
  refine ⟨q,hq,hc,hd,?_⟩
  let N := fun w => normalize (e - j (gradient u w))
  have hN : ContinuousAt N 0 := by
    have hu' := hu.1 0 (mem_ball_self zero_lt_one)
    have hG : ContinuousAt (gradient u) 0 :=
      (toDual ℝ Plane).symm.continuous.continuousAt.comp (hu'.continuousAt_fderiv (by decide))
    have hjc := (continuousAt_const (y := e)).sub (j.continuous.continuousAt.comp hG)
    exact (hjc.norm.inv₀ (by simp [Function.comp_def,gradient,hdu,hunit])).smul hjc
  have hN0 : N 0 = e := by simp [N,gradient,hdu,normalize_eq_self_of_norm_eq_one hunit]
  obtain ⟨f,hf⟩ := hs _ hm.self_of_nhds
  have hne := band_transverse hb hj hv hunit (by
    rw [hv0,mul_div_cancel₀ _ hb.ne',hy,bandPoint,hpx]) hf
  have ht : fderiv ℝ f (bandPoint (p x) (n x) (a x)) (n x) ≠ 0 := by
    rcases he with h|h <;> simpa only [h,map_neg,neg_ne_zero] using hne
  have hq' : Tendsto q (𝓝 x) (𝓝 0) := by simpa only [hq] using hc.continuousAt.tendsto
  refine band_lift_norm hp hn h0 ha hm hf ht hs hmem hsign
    (N := N ∘ q) (d := fun z => b * H (q z))
    ((show ContinuousAt N (q x) by rwa [hq]).comp hc.continuousAt)
    (continuousAt_const.mul ((show ContinuousAt H (q x) by rwa [hq]).comp hc.continuousAt))
    ?_ ?_
  · rw [Function.comp_apply,hq,hN0,hh0,mul_div_cancel₀ _ hb.ne',hy]
  filter_upwards [hg,hq'.eventually hl] with z hz hz'
  rw [hz]
  exact ⟨mul_pos hb hz'.1,hz'.2⟩

end RemovableSingularityLean.Weights
