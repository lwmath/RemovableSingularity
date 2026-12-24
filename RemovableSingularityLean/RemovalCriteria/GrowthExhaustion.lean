/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapGeometricField
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Exhaustion by dyadic annuli

§3. Each fixed annulus lies in every later one, so the limiting
bound holds on it. Taking the supremum gives the bound on the punctured ball.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology MeasureTheory Metric LocalGeometry

theorem growth_exhaustion {S : Set E3} {ρ s K C : ℝ} {b : ℕ → ℝ}
    (h0 : (0 : E3) ∉ S) (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ᶠ j : ℕ in atTop,
      (∫⁻ x in (S ∩ ball (0 : E3) ρ) ∩ {x | Real.exp (-((j : ℝ) * Real.log 2)) < ‖x‖},
        ENNReal.ofReal (‖x‖ ^ s * gapBaseCurvature S x ^ 2) ∂surfaceMeasure E3) ≤
          ENNReal.ofReal (K + C * b j)) :
    (∫⁻ x in S ∩ ball (0 : E3) ρ,
      ENNReal.ofReal (‖x‖ ^ s * gapBaseCurvature S x ^ 2) ∂surfaceMeasure E3) ≤
        ENNReal.ofReal K := by
  let U := fun j : ℕ =>
    (S ∩ ball (0 : E3) ρ) ∩ {x | Real.exp (-((j : ℝ) * Real.log 2)) < ‖x‖}
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm : Monotone U := by
    intro i j hij x hx
    exact ⟨hx.1, lt_of_le_of_lt (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hlog.le))) hx.2⟩
  have he : S ∩ ball (0 : E3) ρ = ⋃ j, U j := by
    refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun _ => Set.inter_subset_left)
    intro x hx
    have hx' : 0 < ‖x‖ := norm_pos_iff.mpr (fun h => h0 (h ▸ hx.1))
    obtain ⟨j, hj⟩ := exists_nat_gt (-Real.log ‖x‖ / Real.log 2)
    refine Set.mem_iUnion.mpr ⟨j, hx, (Real.lt_log_iff_exp_lt hx').mp ?_⟩
    simpa only [neg_neg] using neg_lt_neg ((div_lt_iff₀ hlog).mp hj)
  have ht : Tendsto (fun j => ENNReal.ofReal (K + C * b j)) atTop (𝓝 (ENNReal.ofReal K)) := by
    simpa only [mul_zero, add_zero] using ENNReal.tendsto_ofReal
      ((tendsto_const_nhds (x := K)).add (hb.const_mul C))
  rw [he, setLIntegral_iUnion_of_directed _ hm.directed_le]
  refine iSup_le fun i => ge_of_tendsto ht ?_
  filter_upwards [h, eventually_ge_atTop i] with j hj hij
  exact (lintegral_mono_set (hm hij)).trans hj

end RemovableSingularityLean.RemovalCriteria
