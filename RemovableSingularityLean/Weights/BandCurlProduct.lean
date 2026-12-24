/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlScaleCut
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.NormNum

/-!
# Multiplication by a local coefficient in the cancellation integral

§7. The coefficient provides the compact support required by
the cancellation identity. The values and the gradients converge
along the same sequence of ambient approximations.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry InnerProductSpace MeasureTheory Topology
open scoped ContDiff ENNReal

local notation "μ" => surfaceMeasure E3

theorem band_curl_product {S : Set E3} {a u : E3 → ℝ} {ψ : ℕ → E3 → ℝ} {L : E3 → E3}
    (hs : S ⊆ closedBall (0:E3) 1) (hm : μ S < ⊤)
    (ha : ContDiff ℝ 1 a) (hk : IsCompact (S ∩ tsupport a))
    (hψ : ∀ n, ContDiff ℝ 1 (ψ n)) (hl : MemLp L 2 ((μ).restrict S))
    (hd : Tendsto (fun n => eLpNorm (gradient (ψ n) - L) 2 ((μ).restrict S)) atTop (𝓝 0))
    (hp : ∀ y ∈ S, Tendsto (fun n => ψ n y) atTop (𝓝 (u y)))
    (hv : Tendsto (fun n => eLpNorm (ψ n - u) 2 ((μ).restrict S)) atTop (𝓝 0)) :
    let G := fun x => u x • gradient a x + a x • L x
    (∀ n, ContDiff ℝ 1 (a * ψ n)) ∧ (∀ n, IsCompact (S ∩ tsupport (a * ψ n))) ∧
    (∀ n, MemLp (gradient (a * ψ n)) 2 ((μ).restrict S)) ∧ MemLp G 2 ((μ).restrict S) ∧
    Tendsto (fun n => eLpNorm (gradient (a * ψ n) - G) 2 ((μ).restrict S)) atTop (𝓝 0) ∧
    (∀ y ∈ S, Tendsto (fun n => (a * ψ n) y) atTop (𝓝 ((a*u) y))) ∧
    Tendsto (fun n => eLpNorm (a * ψ n - a * u) 2 ((μ).restrict S)) atTop (𝓝 0) := by
  intro G
  have hc n := ha.mul (hψ n)
  have hu : MemLp u 2 ((μ).restrict S) := by
    obtain ⟨n,hn⟩ := (hv.eventually_lt_const ENNReal.zero_lt_top).exists
    have hi := band_curl_scale_bounded hs hm (hψ n).continuous 2
    have hi' : MemLp (ψ n - u) 2 ((μ).restrict S) := hn
    simpa only [sub_sub_cancel] using hi.sub hi'
  have ha' := band_curl_scale_bounded hs hm ha.continuous ∞
  have hga : Continuous (gradient a) :=
    (toDual ℝ E3).symm.continuous.comp (ha.continuous_fderiv one_ne_zero)
  have hg := band_curl_scale_bounded hs hm hga ∞
  refine ⟨hc,?_,fun n => band_curl_scale_bounded hs hm
    ((toDual ℝ E3).symm.continuous.comp ((hc n).continuous_fderiv one_ne_zero)) 2,
    (hu.smul hg).add (ha'.smul hl),?_,fun y hy => tendsto_const_nhds.mul (hp y hy),?_⟩
  · intro n
    have ht : tsupport (a * ψ n) ⊆ tsupport a := tsupport_mul_subset_left
    rw [← inter_eq_self_of_subset_right ht,← inter_assoc]
    exact hk.inter_right (isClosed_tsupport _)
  · have h₁ := ENNReal.Tendsto.mul_const hv (Or.inr hg.eLpNorm_ne_top)
    have h₂ := ENNReal.Tendsto.const_mul hd (Or.inr ha'.eLpNorm_ne_top)
    have h := h₁.add h₂
    rw [zero_mul,mul_zero,zero_add] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) ?_
    intro n
    have he : gradient (a * ψ n) - G =
        (ψ n - u) • gradient a + a • (gradient (ψ n) - L) := by
      funext x
      change gradient (a * ψ n) x - (u x • gradient a x + a x • L x) =
        (ψ n x - u x) • gradient a x + a x • (gradient (ψ n) x - L x)
      rw [gradient,gradient,gradient,fderiv_mul (ha.differentiable one_ne_zero x)
        ((hψ n).differentiable one_ne_zero x),map_add,map_smul,map_smul,sub_smul,smul_sub]
      abel
    dsimp only
    rw [he]
    exact (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add
      (eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top_of_pos 2 (by norm_num))
      (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos 2 (by norm_num)))
  have ht := ENNReal.Tendsto.const_mul hv (Or.inr ha'.eLpNorm_ne_top)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) ?_
  intro n
  dsimp only
  rw [← mul_sub]
  simpa only [smul_eq_mul] using eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos
    («μ» := (μ).restrict S) (φ := a) (f := ψ n - u) 2 (by norm_num)

end RemovableSingularityLean.Weights
