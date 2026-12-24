/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.NormNum

/-!
# Summing approximations for the stability test

§4. The target gradient on the relative support is the sum of
the target gradients of the partition pieces.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory Filter LocalGeometry
open scoped ENNReal ContDiff Topology RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {K S : Set E3} {μ : Measure E3} {f : ι → E3 → ℝ}
  {φ : ι → ℕ → E3 → ℝ} {w ζ : E3 → ℝ} {L : E3 → E3}

private theorem sum_limit {E : Type*} [NormedAddCommGroup E]
    {u : ι → ℕ → E3 → E} {v : ℕ → E3 → E}
    (ht : ∀ i, Tendsto (fun n => eLpNorm (u i n) 2 μ) atTop (𝓝 0))
    (he : ∀ n, ∀ᵐ x ∂μ, v n x = ∑ i, u i n x) :
    Tendsto (fun n => eLpNorm (v n) 2 μ) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (Finset.univ : Finset ι) fun i _ => ht i
  simp only [Finset.sum_const_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) ?_
  intro n
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  filter_upwards [he n] with x hx
  simpa only [Finset.sum_apply] using hx

private theorem gradient_sum (hs : embedded_surface S) {x : E3} (hx : x ∈ S)
    (hζ : ContDiff ℝ 1 ζ) (hf : ∀ i, ContDiff ℝ 1 (f i))
    (he : ζ =ᶠ[𝓝 x] fun z => ∑ i, f i z) :
    gapBaseGradient S ζ x = ∑ i, gapBaseGradient S (f i) x := by
  obtain ⟨g,hg⟩ := hs x hx
  have hd : ∀ i ∈ Finset.univ, DifferentiableAt ℝ (f i) x :=
    fun i _ => (hf i).differentiable one_ne_zero _
  have h : gradient ζ x = ∑ i, gradient (f i) x := by
    simp only [gradient, he.fderiv_eq, fderiv_fun_sum hd, map_sum]
  rw [higher_gradient_local hs hx hg (hζ.differentiable one_ne_zero _), h]
  simp only [higher_gradient_local hs hx hg ((hf _).differentiable one_ne_zero _),
    Finset.sum_sub_distrib, inner_sum, Finset.sum_smul]

theorem higher_approx_sum (hs : embedded_surface S) (hk : MeasurableSet K) (hks : K ⊆ S)
    (hζ : ContDiff ℝ 1 ζ) (hf : ∀ i, ContDiff ℝ 1 (f i))
    (he : ∀ x ∈ K, ζ =ᶠ[𝓝 x] fun z => ∑ i, f i z)
    (hc : ∀ i n, ContDiff ℝ 1 (φ i n))
    (ht : ∀ i, Tendsto (fun n => eLpNorm (φ i n - w * f i) 2 (μ.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (gapBaseGradient S (φ i n) -
        (w • gapBaseGradient S (f i) + f i • L)) 2 (μ.restrict K)) atTop (𝓝 0)) :
    let u := fun n x => ∑ i, φ i n x
    (∀ n, ContDiff ℝ 1 (u n)) ∧
    Tendsto (fun n => eLpNorm (u n - w * ζ) 2 (μ.restrict K)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (gapBaseGradient S (u n) -
      (w • gapBaseGradient S ζ + ζ • L)) 2 (μ.restrict K)) atTop (𝓝 0) := by
  intro u
  have hu (n) : ContDiff ℝ 1 (u n) := ContDiff.sum (fun i _ => hc i n)
  refine ⟨hu,sum_limit (fun i => (ht i).1) ?_,sum_limit (fun i => (ht i).2) ?_⟩
  · intro n
    filter_upwards [ae_restrict_mem hk] with x hx
    simp only [u, Pi.sub_apply, Pi.mul_apply, (he x hx).self_of_nhds, Finset.mul_sum,
      Finset.sum_sub_distrib]
  intro n
  filter_upwards [ae_restrict_mem hk] with x hx
  change gapBaseGradient S (u n) x - (w x • gapBaseGradient S ζ x + ζ x • L x) =
    ∑ i, (gapBaseGradient S (φ i n) x - (w x • gapBaseGradient S (f i) x + f i x • L x))
  rw [gradient_sum hs (hks hx) hζ hf (he x hx), (he x hx).self_of_nhds,
    gradient_sum hs (hks hx) (hu n) (fun i => hc i n) EventuallyEq.rfl,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul]

end RemovableSingularityLean.OneSidedCurvature
