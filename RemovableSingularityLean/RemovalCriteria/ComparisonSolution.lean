/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonLp
public import RemovableSingularityLean.RemovalCriteria.ComparisonSubstitution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

/-!
# Local solution of the comparison equation in the frozen source variable

§3. The parameter determines a frame, a scale, and a lifted
boundary jet. Use the zero-boundary inverse of the frozen operator through
its value, gradient and Hessian maps U, V and H. This step only needs the
contraction identity for H. Realization of these maps by a Dirichlet inverse
and regularity of the resulting solution are separate obligations.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter MeasureTheory Metric Topology
open scoped ENNReal

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : Plane) 1
local notation "Frame" => (Plane →L[ℝ] E3)

theorem comparison_shift_solution {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] {μ : Measure K} [IsFiniteMeasure μ]
    {F : E3 → E3 → ℝ} {a : P} {h r : P → ℝ} {n : P → E3} {i : P → Frame}
    {v : P → C(K, ℝ)} {p : P → C(K, Plane)} {w : Fin 2 → Fin 2 → P → Lp ℝ 4 μ}
    (U : Lp ℝ 4 μ →L[ℝ] C(K, ℝ)) (V : Lp ℝ 4 μ →L[ℝ] C(K, Plane))
    (H : Fin 2 → Fin 2 → Lp ℝ 4 μ →L[ℝ] Lp ℝ 4 μ)
    (hh : ContDiffAt ℝ 1 h a) (hn : ContDiffAt ℝ 1 n a) (hi : ContDiffAt ℝ 1 i a)
    (hv : ContDiffAt ℝ 1 v a) (hp : ContDiffAt ℝ 1 p a) (hw : ∀ j k, ContDiffAt ℝ 1 (w j k) a)
    (hr : ContDiffAt ℝ 1 r a) (hr₀ : r a = 0)
    (hh₀ : h a = 0) (hp₀ : p a = 0) (hw₀ : ∀ j k, w j k a = 0)
    (hF : ContDiffAt ℝ 3 (Function.uncurry F) (0, n a))
    {D : Matrix (Fin 2) (Fin 2) ℝ}
    (hD : ∀ j k, comparisonA F 1 (n a) (i a) 0 0 0 j k = D j k)
    (hinv : ∀ x, ∑ j, ∑ k, D j k • H j k x = x) :
    let u := fun q : P × Lp ℝ 4 μ => U q.2 + v q.1
    let g := fun q : P × Lp ℝ 4 μ => V q.2 + p q.1
    let solves := fun q : P × Lp ℝ 4 μ => ∀ᵐ y ∂μ,
      (∑ j, ∑ k, comparisonA F 1 (n q.1) (i q.1)
        (h q.1 • y.val) (r q.1 + h q.1 * u q y) (g q y) j k *
        (H j k q.2 y + w j k q.1 y)) =
        h q.1 * comparisonB F 1 (n q.1) (i q.1)
        (h q.1 • y.val) (r q.1 + h q.1 * u q y) (g q y)
    ∃ z : P → Lp ℝ 4 μ, z a = 0 ∧ ContDiffAt ℝ 1 z a ∧
      (∀ᶠ q in 𝓝 a, solves (q, z q)) ∧
      ∀ᶠ q in 𝓝 (a, (0 : Lp ℝ 4 μ)), solves q ↔ z q.1 = q.2 := by
  intro u g solves
  let x := (a, (0 : Lp ℝ 4 μ))
  have hu : ContDiffAt ℝ 1 u x :=
    (U.contDiff.contDiffAt.comp x contDiffAt_snd).add (hv.comp x contDiffAt_fst)
  have hg : ContDiffAt ℝ 1 g x :=
    (V.contDiff.contDiffAt.comp x contDiffAt_snd).add (hp.comp x contDiffAt_fst)
  have hg₀ : g x = 0 := by simp [g, x, hp₀]
  obtain ⟨A, b, hA, hb, he⟩ := comparison_shift_substitution (F := F)
    (hh.comp x contDiffAt_fst) (hn.comp x contDiffAt_fst) (hi.comp x contDiffAt_fst)
    hu hg (hr.comp x contDiffAt_fst) hr₀ hh₀ hg₀ hF
  have hf (j k) (y : K) : A j k (a, 0) y = D j k := by
    have H := (he.self_of_nhds y).1 j k
    simp only [Function.comp_apply, hg₀, ContinuousMap.zero_apply, show x.1 = a from rfl, hh₀, hr₀,
      zero_smul, zero_mul, add_zero] at H
    exact H.trans (hD j k)
  obtain ⟨z, hz, hc, heq, huniq⟩ := comparison_lp A H w h b hA hw hh hb hw₀ hh₀ hf hinv
  let R := fun q : P × Lp ℝ 4 μ => ∀ᵐ y ∂μ,
    (∑ j, ∑ k, A j k q y * (H j k q.2 y + w j k q.1 y)) = h q.1 * b q y
  have hsame : ∀ᶠ q in 𝓝 x, R q ↔ solves q := by
    filter_upwards [he] with q hq
    unfold R solves
    apply eventually_congr
    filter_upwards with y
    have he' := (hq y).2
    simp only [Function.comp_apply] at he'
    simp only [(hq y).1, he', Function.comp_apply]
  refine ⟨z, hz, hc, ?_, ?_⟩
  · have ht : Tendsto (fun q => (q, z q)) (𝓝 a) (𝓝 x) := by
      unfold x
      rw [← hz]
      exact tendsto_id.prodMk_nhds hc.continuousAt
    filter_upwards [heq, ht.eventually hsame] with q hq hq'
    exact hq'.mp hq
  · filter_upwards [huniq, hsame] with q hq hq'
    exact hq'.symm.trans hq

theorem comparison_solution {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] {μ : Measure K} [IsFiniteMeasure μ]
    {F : E3 → E3 → ℝ} {a : P} {h : P → ℝ} {n : P → E3} {i : P → Frame}
    {v : P → C(K, ℝ)} {p : P → C(K, Plane)} {w : Fin 2 → Fin 2 → P → Lp ℝ 4 μ}
    (U : Lp ℝ 4 μ →L[ℝ] C(K, ℝ)) (V : Lp ℝ 4 μ →L[ℝ] C(K, Plane))
    (H : Fin 2 → Fin 2 → Lp ℝ 4 μ →L[ℝ] Lp ℝ 4 μ)
    (hh : ContDiffAt ℝ 1 h a) (hn : ContDiffAt ℝ 1 n a) (hi : ContDiffAt ℝ 1 i a)
    (hv : ContDiffAt ℝ 1 v a) (hp : ContDiffAt ℝ 1 p a) (hw : ∀ j k, ContDiffAt ℝ 1 (w j k) a)
    (hh₀ : h a = 0) (hp₀ : p a = 0) (hw₀ : ∀ j k, w j k a = 0)
    (hF : ContDiffAt ℝ 3 (Function.uncurry F) (0, n a))
    {D : Matrix (Fin 2) (Fin 2) ℝ}
    (hD : ∀ y t j k, comparisonA F 0 (n a) (i a) y t 0 j k = D j k)
    (hinv : ∀ x, ∑ j, ∑ k, D j k • H j k x = x) :
    let u := fun q : P × Lp ℝ 4 μ => U q.2 + v q.1
    let g := fun q : P × Lp ℝ 4 μ => V q.2 + p q.1
    let solves := fun q : P × Lp ℝ 4 μ => ∀ᵐ y ∂μ,
      (∑ j, ∑ k, comparisonA F (h q.1) (n q.1) (i q.1) y.val (u q y) (g q y) j k *
        (H j k q.2 y + w j k q.1 y)) =
        comparisonB F (h q.1) (n q.1) (i q.1) y.val (u q y) (g q y)
    ∃ z : P → Lp ℝ 4 μ, z a = 0 ∧ ContDiffAt ℝ 1 z a ∧
      (∀ᶠ q in 𝓝 a, solves (q, z q)) ∧
      ∀ᶠ q in 𝓝 (a, (0 : Lp ℝ 4 μ)), solves q ↔ z q.1 = q.2 := by
  have hm := comparison_shift_solution (F := F) (r := fun _ => 0) U V H hh hn hi hv hp hw
    contDiffAt_const rfl hh₀ hp₀ hw₀ hF (D := D) (by
      intro j k
      simpa [comparisonA] using hD 0 0 j k) hinv
  simpa only [comparisonA, comparisonB, map_smul, zero_add, one_smul, smul_add, smul_smul,
    one_mul] using hm

end RemovableSingularityLean.RemovalCriteria
