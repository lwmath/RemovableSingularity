/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Stability under strong L² approximation

§2 and §4. On a fixed compact subset of the surface,
curvature is a bounded multiplier on L². Pass the potential and the
two energy terms to the limit with the same stability constant.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open MeasureTheory Set Filter LocalGeometry RemovalCriteria
open scoped ENNReal Topology RealInnerProductSpace

local notation "μ" => surfaceMeasure E3
local notation "E" => ENNReal.ofReal

private theorem higher_limit_square {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ν : Measure E3} {u : ℕ → E3 → H} {v : E3 → H}
    (hu : ∀ n, MemLp (u n) 2 ν) (hv : MemLp v 2 ν)
    (ht : Tendsto (fun n => eLpNorm (u n - v) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖u n x‖ ^ 2 ∂ν) atTop (𝓝 (∫ x, ‖v x‖ ^ 2 ∂ν)) := by
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu v hv).mpr ht
  have he {w : E3 → H} (hw : MemLp w 2 ν) :
      ⟪hw.toLp w, hw.toLp w⟫ = ∫ x, ‖w x‖ ^ 2 ∂ν := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  simpa only [he] using h.inner (𝕜 := ℝ) h

private theorem higher_limit_weight {ν : Measure E3} {κ v : E3 → ℝ} {φ : ℕ → E3 → ℝ}
    (hκ : MemLp κ ∞ ν) (hφ : ∀ n, MemLp (φ n) 2 ν) (hv : MemLp v 2 ν)
    (ht : Tendsto (fun n => eLpNorm (φ n - v) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, κ x ^ 2 * φ n x ^ 2 ∂ν) atTop
      (𝓝 (∫ x, κ x ^ 2 * v x ^ 2 ∂ν)) := by
  have h := ENNReal.Tendsto.const_mul ht (Or.inr hκ.eLpNorm_ne_top)
  rw [mul_zero] at h
  have he : Tendsto (fun n => eLpNorm (κ * φ n - κ * v) 2 ν) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) ?_
    intro n
    dsimp only
    rw [← mul_sub]
    exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 hκ.aestronglyMeasurable
  simpa only [Pi.mul_apply, Real.norm_eq_abs, sq_abs, mul_pow] using
    higher_limit_square (fun n => hκ.mul (hφ n)) (hκ.mul hv) he

theorem higher_stability_limit {S K : Set E3} {Cs : ℝ} {φ : ℕ → E3 → ℝ} {G : ℕ → E3 → E3}
    {v : E3 → ℝ} {W : E3 → E3} (hCs : 0 < Cs) (hs : embedded_surface S)
    (hk : IsCompact K) (hks : K ⊆ S)
    (hφ : ∀ n, MemLp (φ n) 2 ((μ).restrict K)) (hG : ∀ n, MemLp (G n) 2 ((μ).restrict K))
    (hv : MemLp v 2 ((μ).restrict K)) (hW : MemLp W 2 ((μ).restrict K))
    (ht : Tendsto (fun n => eLpNorm (φ n - v) 2 ((μ).restrict K)) atTop (𝓝 0))
    (ht' : Tendsto (fun n => eLpNorm (G n - W) 2 ((μ).restrict K)) atTop (𝓝 0))
    (hstab : ∀ n, (∫ x in K, gapBaseCurvature S x ^ 2 * φ n x ^ 2 ∂μ) ≤
      Cs * (∫ x in K, ‖G n x‖ ^ 2 + φ n x ^ 2 ∂μ)) :
    (∫⁻ x in K, E (gapBaseCurvature S x ^ 2 * v x ^ 2) ∂μ) ≤
      E Cs * (∫⁻ x in K, E (‖W x‖ ^ 2 + v x ^ 2) ∂μ) := by
  have hc := (continuousOn_gapBaseCurvature hs).mono hks
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc
  have hκ : MemLp (gapBaseCurvature S) ∞ ((μ).restrict K) :=
    memLp_top_of_bound (hc.aestronglyMeasurable hk.measurableSet) C
      ((ae_restrict_mem hk.measurableSet).mono hC)
  have hleft := higher_limit_weight hκ hφ hv ht
  have hright := ((higher_limit_square hG hW ht').add (higher_limit_square hφ hv ht)).const_mul Cs
  simp only [Real.norm_eq_abs, sq_abs] at hright
  have hle := le_of_tendsto_of_tendsto' hleft hright fun n => by
    rw [← integral_add (hG n).norm.integrable_sq (hφ n).integrable_sq]
    exact hstab n
  have hi : Integrable (fun x => gapBaseCurvature S x ^ 2 * v x ^ 2) ((μ).restrict K) := by
    simpa only [Pi.mul_apply, mul_pow] using (hκ.mul (r := 2) hv).integrable_sq
  have hj : Integrable (fun x => ‖W x‖ ^ 2 + v x ^ 2) ((μ).restrict K) :=
    hW.norm.integrable_sq.add hv.integrable_sq
  rw [← integral_add hW.norm.integrable_sq hv.integrable_sq] at hle
  rw [← ofReal_integral_eq_lintegral_ofReal hi
      (.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal hj
      (.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)),
    ← ENNReal.ofReal_mul hCs.le]
  exact ENNReal.ofReal_le_ofReal hle

end RemovableSingularityLean.OneSidedCurvature
