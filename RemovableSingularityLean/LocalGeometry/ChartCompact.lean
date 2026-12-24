/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Uniform bounds on the compact subchart

§2. Use the compact bundle of orthogonal pairs of unit
vectors. This supplies one lower bound for all transverse directions and
joint derivative bounds in the form needed by the chart Euler equation.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {F : E × E → ℝ} {k : Set E}

omit [FiniteDimensional ℝ E] in
private theorem chart_lower_of_unit {H : E × E →L[ℝ] E × E →L[ℝ] ℝ}
    {n : E} {m : ℝ} (hh : ∀ v : E, ‖v‖ = 1 → ⟪n, v⟫ = 0 → m ≤ H (0, v) (0, v))
    (w : E) (hw : ⟪n, w⟫ = 0) : m * ‖w‖ ^ 2 ≤ H (0, w) (0, w) := by
  by_cases hz : w = 0
  · rw [hz, show ((0, 0) : E × E) = 0 from rfl, map_zero]
    simp
  let v := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have ho : ⟪n, v⟫ = 0 := by simp only [v, real_inner_smul_right, hw, mul_zero]
  have he : ((0, w) : E × E) = ‖w‖ • (0, v) := by
    simp only [Prod.smul_mk, smul_zero, v, smul_inv_smul₀ (norm_ne_zero_iff.mpr hz)]
  rw [he, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    mul_comm m]
  exact mul_le_mul_of_nonneg_left (hh v hv ho) (sq_nonneg _)

/-- H1, the three joint derivative bounds, and H3 for the same compact
set of positions. The constants are chosen before the graph and tests. -/
theorem chart_compact_bounds (hk : IsCompact k)
    (hc : ∀ x ∈ k, ∀ n : E, ‖n‖ = 1 → ContDiffAt ℝ 3 F (x, n))
    (hp : ∀ x ∈ k, ∀ n : E, ‖n‖ = 1 → 0 < F (x, n))
    (he : ∀ x ∈ k, ∀ n : E, ‖n‖ = 1 → ∀ w : E, ⟪n, w⟫ = 0 → w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ F) (x, n) (0, w) (0, w)) :
    ∃ m L : ℝ, 0 < m ∧ 0 < L ∧ ∀ x ∈ k, ∀ n : E, ‖n‖ = 1 →
      (m ≤ F (x, n) ∧ F (x, n) ≤ L) ∧
      (‖fderiv ℝ F (x, n)‖ ≤ L ∧ ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ F) (x, n)) ≤ L ∧
        ‖iteratedFDeriv ℝ 3 F (x, n)‖ ≤ L) ∧
      ∀ w : E, ⟪n, w⟫ = 0 →
        m * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) (x, n) (0, w) (0, w) := by
  let S := sphere (0 : E) 1
  let B := k ×ˢ S
  let H : (E × E) → E × E →L[ℝ] E × E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ F)
  have hs : IsCompact S := isCompact_sphere _ _
  have hb : IsCompact B := hk.prod hs
  have hf (p) (h : p ∈ B) : ContDiffAt ℝ 3 F p :=
    hc _ h.1 _ (mem_sphere_zero_iff_norm.mp h.2)
  have hf₀ : ContinuousOn F B := fun p h => (hf p h).continuousAt.continuousWithinAt
  have hf₁ : ContinuousOn (fderiv ℝ F) B :=
    fun p h => ((hf p h).continuousAt_fderiv (by decide)).continuousWithinAt
  have hf₂ : ContinuousOn H B := fun p h =>
    (((hf p h).fderiv_right (m := 2) le_rfl).continuousAt_fderiv (by decide)).continuousWithinAt
  have hf₃ : ContinuousOn (iteratedFDeriv ℝ 3 F) B :=
    fun p h => ((hf p h).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt
  let C := (B ×ˢ S) ∩ {p : (E × E) × E | ⟪p.1.2, p.2⟫ = 0}
  have hC : IsCompact C := (hb.prod hs).inter_right
    (isClosed_eq (continuous_fst.snd.inner continuous_snd) continuous_const)
  let Q := fun p : (E × E) × E => H p.1 (0, p.2) (0, p.2)
  have hv : ContinuousOn (fun p : (E × E) × E => ((0, p.2) : E × E)) C :=
    continuousOn_const.prodMk continuousOn_snd
  have hm : MapsTo Prod.fst C B := fun _ h => h.1.1
  have hQ : ContinuousOn Q C :=
    ((hf₂.comp' continuousOn_fst hm).clm_apply hv).clm_apply hv
  obtain ⟨b, hb', hq⟩ := hC.exists_forall_le' hQ (a := 0)
    (fun p h => he _ h.1.1.1 _ (mem_sphere_zero_iff_norm.mp h.1.1.2) _ h.2
      (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp h.1.2).trans_ne one_ne_zero)))
  obtain ⟨a, ha, hl⟩ := hb.exists_forall_le' hf₀ (a := 0)
    (fun p h => hp _ h.1 _ (mem_sphere_zero_iff_norm.mp h.2))
  obtain ⟨d, hd⟩ := hb.exists_bound_of_continuousOn hf₀
  obtain ⟨d₁, hd₁⟩ := hb.exists_bound_of_continuousOn (f := fderiv ℝ F) hf₁
  have hi₂ : ContinuousOn (iteratedFDeriv ℝ 2 F) B :=
    fun p h => ((hf p h).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt
  obtain ⟨d₂, hd₂⟩ := hb.exists_bound_of_continuousOn hi₂
  simp only [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at hd₂
  obtain ⟨d₃, hd₃⟩ := hb.exists_bound_of_continuousOn hf₃
  refine ⟨min a b, max 1 (max (max d d₁) (max d₂ d₃)), lt_min ha hb',
    zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro x hx n hn
  have h : (x, n) ∈ B := ⟨hx, mem_sphere_zero_iff_norm.mpr hn⟩
  refine ⟨⟨(min_le_left _ _).trans (hl _ h), (le_abs_self _).trans ((hd _ h).trans ?_)⟩,
    ⟨(hd₁ _ h).trans ?_, (hd₂ _ h).trans ?_, (hd₃ _ h).trans ?_⟩, chart_lower_of_unit ?_⟩
  · exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
  · exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  · intro w hw ho
    exact (min_le_right _ _).trans (hq ((x, n), w) ⟨⟨h, mem_sphere_zero_iff_norm.mpr hw⟩, ho⟩)

end RemovableSingularityLean.LocalGeometry
