/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonDirichlet
public import RemovableSingularityLean.RemovalCriteria.ComparisonLinear
public import RemovableSingularityLean.RemovalCriteria.ComparisonSolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.NormNum

/-!
# The zero-boundary correction for the comparison disk

§3. Solve near a single frame with independently variable scale
and vertical displacement. The physical displacement is h times the height.
Only the frozen constant matrix uses DIR-L4. The coefficients in the
resulting equation are evaluated on the corrected graph.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter MeasureTheory Metric Topology
open scoped ENNReal RealInnerProductSpace

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : Plane) 1
local notation "Frame" => (Plane →L[ℝ] E3)
local notation "L" => Lp ℝ 4 diskVolume

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
local notation "Q" => (P × ℝ × ℝ)

theorem comparison_correction (hdir : diskDirichletL4) {F : E3 → E3 → ℝ}
    {a : P} {n : P → E3} {i : P → Frame} {I : Plane →ₗᵢ[ℝ] E3} {l : ℝ}
    {v : P → C(K, ℝ)} {p : P → C(K, Plane)} {w : Fin 2 → Fin 2 → P → L}
    (hn : ContDiffAt ℝ 1 n a) (hi : ContDiffAt ℝ 1 i a)
    (hv : ContDiffAt ℝ 1 v a) (hp : ContDiffAt ℝ 1 p a) (hw : ∀ j k, ContDiffAt ℝ 1 (w j k) a)
    (hp₀ : p a = 0) (hw₀ : ∀ j k, w j k a = 0)
    (hn₀ : ‖n a‖ = 1) (hi₀ : i a = I.toContinuousLinearMap) (ho : ∀ y, ⟪n a, I y⟫ = 0)
    (hF : ContDiffAt ℝ 3 (Function.uncurry F) (0, n a)) (hl : 0 < l)
    (hell : ∀ z, ⟪n a, z⟫ = 0 → l * ‖z‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F 0)) (n a) z z) :
    let b : Q := (a, 0, 0)
    ∃ (u : Q → C(K, ℝ)) (g : Q → C(K, Plane)) (W : Fin 2 → Fin 2 → Q → L),
      u b = 0 ∧ g b = 0 ∧ (∀ j k, W j k b = 0) ∧
      ContDiffAt ℝ 1 u b ∧ ContDiffAt ℝ 1 g b ∧ (∀ j k, ContDiffAt ℝ 1 (W j k) b) ∧
      (∀ q, diskJet (u q) (g q) (fun j k => W j k q)) ∧
      (∀ q (y : K), ‖y.val‖ = 1 → u q y = 0) ∧
      (∀ᶠ q in 𝓝 a, (∀ j k, w j k q = 0) →
        u (q,0,0) = 0 ∧ g (q,0,0) = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ q in 𝓝 b,
        (∀ y z : K, ‖g q y - g q z‖ ≤ ε * Real.sqrt (dist y z)) ∧
        ∀ t : ℝ, q.2.2 = q.2.1 * t → ∀ᵐ y ∂diskVolume,
          let A := u q y + v q.1 y + t
          let G := g q y + p q.1 y
          (∑ j, ∑ k, comparisonA F q.2.1 (n q.1) (i q.1) y.val A G j k *
            (W j k q y + w j k q.1 y)) =
            comparisonB F q.2.1 (n q.1) (i q.1) y.val A G := by
  intro b
  obtain ⟨D, hs, hd, _, hD⟩ := comparison_frozen hn₀ ho hF hell
  obtain ⟨U, V, H, C, _, hx⟩ := hdir D l hl hs hd
  have he (j k) : comparisonA F 1 (n a) (i a) 0 0 0 j k = D j k := by
    rw [hi₀]
    simpa [comparisonA] using hD 0 0 j k
  obtain ⟨z, hz, hc, hsol, huniq⟩ := comparison_shift_solution (F := F) (a := b) (D := D)
    U V H contDiffAt_snd.fst (hn.comp b contDiffAt_fst) (hi.comp b contDiffAt_fst)
    (hv.comp b contDiffAt_fst) (hp.comp b contDiffAt_fst)
    (fun j k => (hw j k).comp b contDiffAt_fst) contDiffAt_snd.snd rfl rfl hp₀ hw₀ hF he
    (fun x => (hx x).1)
  refine ⟨U ∘ z, V ∘ z, fun j k => H j k ∘ z, by simp [hz], by simp [hz], by simp [hz],
    U.contDiff.contDiffAt.comp b hc, V.contDiff.contDiffAt.comp b hc,
    fun j k => (H j k).contDiff.contDiffAt.comp b hc,
    fun q => (hx (z q)).2.2.1, fun q => (hx (z q)).2.1, ?_, ?_⟩
  · have ht : Tendsto (fun q : P => ((q,(0 : ℝ),(0 : ℝ)), (0 : L))) (𝓝 a) (𝓝 (b,0)) :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually huniq] with q hq
    intro hq'
    have hzero : z (q,0,0) = 0 := by
      apply hq.mp
      filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 4) (μ := diskVolume)] with y hy
      simp only [Function.comp_apply, map_zero, hq', hy, Pi.zero_apply, add_zero, mul_zero, zero_mul,
        Finset.sum_const_zero]
    simp [hzero]
  intro ε hε
  have hsmall : ∀ᶠ q in 𝓝 b, C * ‖z q‖ < ε :=
    (continuousAt_const.mul hc.continuousAt.norm).eventually
      (gt_mem_nhds (by simpa [hz] using hε : C * ‖z b‖ < ε))
  filter_upwards [hsmall, hsol] with q hq hq'
  refine ⟨fun y y' => ((hx (z q)).2.2.2 y y').trans
    (mul_le_mul_of_nonneg_right hq.le (Real.sqrt_nonneg _)), ?_⟩
  intro t ht
  filter_upwards [hq'] with y hy
  have hshift : q.2.2 + q.2.1 * (U (z q) y + v q.1 y) =
      q.2.1 * (U (z q) y + v q.1 y + t) := by rw [ht, mul_add _ _ t, add_comm]
  simp only [Function.comp_apply, ContinuousMap.add_apply, hshift, comparisonA, comparisonB,
    map_smul, one_mul, smul_add, smul_smul] at hy ⊢
  exact hy

end RemovableSingularityLean.RemovalCriteria
