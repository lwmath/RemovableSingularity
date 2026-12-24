/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonProduct
public import RemovableSingularityLean.RemovalCriteria.ComparisonImplicit
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

/-!
# The comparison equation in L⁴ on the disk

§3. The frozen inverse is used only through its four weak
second derivatives H and their contraction with the frozen matrix.
The implicitly solved equation is the almost everywhere equation for
the variable coefficients, including the scale on the mixed trace.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter MeasureTheory Metric Topology
open scoped ENNReal

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : Plane) 1
variable {μ : Measure K}

private theorem comparison_sum_ae (g : Fin 2 → (Lp ℝ 4 μ)) :
    ∀ᵐ y ∂μ, (∑ j, g j : (Lp ℝ 4 μ)) y = ∑ j, g j y := by
  simp only [Fin.sum_univ_two]
  exact Lp.coeFn_add _ _

theorem comparison_lp {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [IsFiniteMeasure μ] {p : P}
    (A : Fin 2 → Fin 2 → P × (Lp ℝ 4 μ) → C(K, ℝ))
    (H : Fin 2 → Fin 2 → (Lp ℝ 4 μ) →L[ℝ] (Lp ℝ 4 μ))
    (w : Fin 2 → Fin 2 → P → (Lp ℝ 4 μ)) (h : P → ℝ) (b : P × (Lp ℝ 4 μ) → C(K, ℝ))
    (hA : ∀ j k, ContDiffAt ℝ 1 (A j k) (p, 0))
    (hw : ∀ j k, ContDiffAt ℝ 1 (w j k) p)
    (hh : ContDiffAt ℝ 1 h p) (hb : ContDiffAt ℝ 1 b (p, 0))
    (hw₀ : ∀ j k, w j k p = 0) (hh₀ : h p = 0)
    {D : Matrix (Fin 2) (Fin 2) ℝ}
    (hfrozen : ∀ j k y, A j k (p, 0) y = D j k)
    (hinv : ∀ x, ∑ j, ∑ k, D j k • H j k x = x) :
    let solves := fun q : P × (Lp ℝ 4 μ) => ∀ᵐ y ∂μ,
      (∑ j, ∑ k, A j k q y * (H j k q.2 y + w j k q.1 y)) = h q.1 * b q y
    ∃ z : P → (Lp ℝ 4 μ), z p = 0 ∧ ContDiffAt ℝ 1 z p ∧
      (∀ᶠ q in 𝓝 p, solves (q, z q)) ∧
      ∀ᶠ q in 𝓝 (p, (0 : (Lp ℝ 4 μ))), solves q ↔ z q.1 = q.2 := by
  intro solves
  obtain ⟨M, hM, hconst⟩ := comparison_product μ
  let L : C(K, ℝ) →L[ℝ] (Lp ℝ 4 μ) := ContinuousMap.toLp 4 μ ℝ
  let B := fun j k => M ∘ A j k
  let T := fun (q : P × (Lp ℝ 4 μ)) j k => B j k q (H j k q.2 + w j k q.1)
  have hlin (x : (Lp ℝ 4 μ)) : ∑ j, ∑ k, B j k (p, 0) (H j k x) = x := by
    refine Eq.trans ?_ (hinv x)
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have heq : A j k (p, 0) = ContinuousMap.const K (D j k) :=
      ContinuousMap.ext fun y => hfrozen j k y
    simp only [B, Function.comp_apply, heq, hconst, smul_apply,
      ContinuousLinearMap.id_apply]
  obtain ⟨_, z, hz, hc, he, hu⟩ := comparison_implicit B H w h (L ∘ b)
    (fun j k => M.contDiff.contDiffAt.comp _ (hA j k)) hw hh
    (L.contDiff.contDiffAt.comp _ hb) hw₀ hh₀ hlin
  have heq (q : P × (Lp ℝ 4 μ)) :
      ((∑ j, ∑ k, T q j k) - h q.1 • L (b q) = 0) ↔ solves q := by
    have hl : ∀ᵐ y ∂μ, (∑ j, ∑ k, T q j k : (Lp ℝ 4 μ)) y =
        ∑ j, ∑ k, A j k q y * (H j k q.2 y + w j k q.1 y) := by
      have hin : ∀ᵐ y ∂μ, ∀ j, (∑ k, T q j k : (Lp ℝ 4 μ)) y =
          ∑ k, A j k q y * (H j k q.2 y + w j k q.1 y) := by
        refine ae_all_iff.mpr fun j => ?_
        have hprod : ∀ᵐ y ∂μ, ∀ k, T q j k y =
            A j k q y * (H j k q.2 y + w j k q.1 y) := by
          refine ae_all_iff.mpr fun k => ?_
          filter_upwards [hM (A j k q) (H j k q.2 + w j k q.1),
            Lp.coeFn_add (H j k q.2) (w j k q.1)] with y hy hy'
          exact hy.trans (congrArg (fun r => A j k q y * r) hy')
        filter_upwards [comparison_sum_ae (T q j), hprod] with y hy hy'
        exact hy.trans (Finset.sum_congr rfl fun k _ => hy' k)
      filter_upwards [comparison_sum_ae (fun j => ∑ k, T q j k), hin] with y hy hy'
      exact hy.trans (Finset.sum_congr rfl fun j _ => hy' j)
    have hr : ∀ᵐ y ∂μ, (h q.1 • L (b q) : (Lp ℝ 4 μ)) y = h q.1 * b q y := by
      filter_upwards [Lp.coeFn_smul (h q.1) (L (b q)),
        ContinuousMap.coeFn_toLp (p := 4) (𝕜 := ℝ) μ (b q)] with y hy hy'
      exact hy.trans (congrArg (fun r => h q.1 * r) hy')
    rw [sub_eq_zero]
    constructor
    · intro he'
      filter_upwards [hl, hr] with y hy hy'
      exact hy.symm.trans ((congrArg (fun f : (Lp ℝ 4 μ) => f y) he').trans hy')
    · intro hs
      apply Lp.ext
      filter_upwards [hl, hr, hs] with y hy hy' hsol
      exact hy.trans (hsol.trans hy'.symm)
  exact ⟨z, hz, hc, he.mono fun q hq => (heq (q, z q)).mp hq,
    hu.mono fun q hq => (heq q).symm.trans hq⟩

end RemovableSingularityLean.RemovalCriteria
