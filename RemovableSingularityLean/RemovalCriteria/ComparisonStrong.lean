/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonCorrection
public import RemovableSingularityLean.RemovalCriteria.ComparisonAdd
import RemovableSingularityLean.RemovalCriteria.ComparisonHeight
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.NormNum

/-!
# Strong comparison solutions for all heights in one neighborhood

§3. The boundary extension and its derivatives may vary with
the frame but are independent of height. Only genuine extension jets are
used in the strong solution conclusion. The correction at height t is
evaluated at displacement ht. Estimates are uniform for |t| ≤ 1.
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

@[expose] def diskStrong (F : E3 → E3 → ℝ) (h : ℝ) (n : E3) (i : Frame)
    (u : C(K, ℝ)) (g : C(K, Plane)) (W : Fin 2 → Fin 2 → L) : Prop :=
  diskJet u g W ∧ ∀ᵐ y ∂diskVolume,
    (∑ j, ∑ k, comparisonA F h n i y.val (u y) (g y) j k * W j k y) =
      comparisonB F h n i y.val (u y) (g y)

theorem comparison_strong_family (hdir : diskDirichletL4) {F : E3 → E3 → ℝ}
    {a : P} {n : P → E3} {i : P → Frame} {I : Plane →ₗᵢ[ℝ] E3} {l : ℝ}
    {v : P → C(K, ℝ)} {p : P → C(K, Plane)} {w : Fin 2 → Fin 2 → P → L}
    (hn : ContDiffAt ℝ 1 n a) (hi : ContDiffAt ℝ 1 i a)
    (hv : ContDiffAt ℝ 1 v a) (hp : ContDiffAt ℝ 1 p a) (hw : ∀ j k, ContDiffAt ℝ 1 (w j k) a)
    (hv₀ : v a = 0) (hp₀ : p a = 0) (hw₀ : ∀ j k, w j k a = 0)
    (hn₀ : ‖n a‖ = 1) (hi₀ : i a = I.toContinuousLinearMap) (ho : ∀ y, ⟪n a, I y⟫ = 0)
    (hF : ContDiffAt ℝ 3 (Function.uncurry F) (0, n a)) (hl : 0 < l)
    (hell : ∀ z, ⟪n a, z⟫ = 0 → l * ‖z‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F 0)) (n a) z z) :
    let b : Q := (a, 0, 0)
    ∃ (u : Q → C(K, ℝ)) (g : Q → C(K, Plane)) (W : Fin 2 → Fin 2 → Q → L),
      ContDiffAt ℝ 1 u b ∧ ContDiffAt ℝ 1 g b ∧ (∀ j k, ContDiffAt ℝ 1 (W j k) b) ∧
      (∀ᶠ q in 𝓝 a, v q = 0 → p q = 0 → (∀ j k, w j k q = 0) →
        u (q,0,0) = 0 ∧ g (q,0,0) = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ q in 𝓝 (a, (0 : ℝ)), ∀ t : ℝ, |t| ≤ 1 →
        let x := fun s : ℝ => (q.1, q.2, q.2 * s)
        let U := u (x t) + ContinuousMap.const K t
        ‖u (x t)‖ < ε ∧ ‖g (x t)‖ < ε ∧ (∀ j k, ‖W j k (x t)‖ < ε) ∧
        (∃ d, HasDerivAt (u ∘ x) d t ∧ ‖d‖ < ε) ∧
        (∃ d, HasDerivAt (g ∘ x) d t ∧ ‖d‖ < ε) ∧
        (∀ y : K, ‖y.val‖ = 1 → U y = v q.1 y + t) ∧
        (∀ y z : K, ‖g (x t) y - g (x t) z‖ ≤
          ε * Real.sqrt (dist y z) + ‖p q.1 y - p q.1 z‖) ∧
        (diskJet (v q.1) (p q.1) (fun j k => w j k q.1) →
          diskStrong F q.2 (n q.1) (i q.1) U (g (x t)) (fun j k => W j k (x t))) := by
  intro b
  obtain ⟨f, G, H, hf, hG, hH, cf, cG, cH, hj, hb, hz, hs⟩ :=
    comparison_correction hdir hn hi hv hp hw hp₀ hw₀ hn₀ hi₀ ho hF hl hell
  let u := fun x : Q => f x + v x.1
  let g := fun x : Q => G x + p x.1
  let W := fun j k (x : Q) => H j k x + w j k x.1
  have cu : ContDiffAt ℝ 1 u b := cf.add (hv.comp b contDiffAt_fst)
  have cg : ContDiffAt ℝ 1 g b := cG.add (hp.comp b contDiffAt_fst)
  have cw (j k) : ContDiffAt ℝ 1 (W j k) b := (cH j k).add ((hw j k).comp b contDiffAt_fst)
  refine ⟨u, g, W, cu, cg, cw, ?_, ?_⟩
  · filter_upwards [hz] with q hq h₁ h₂ h₃
    simp [u, g, h₁, h₂, (hq h₃).1, (hq h₃).2]
  intro ε hε
  have hu : u b = 0 := by simp [u, hf, b, hv₀]
  have hg : g b = 0 := by simp [g, hG, b, hp₀]
  have hW : ∀ᶠ x in 𝓝 b, ∀ j k, ‖W j k x‖ < ε := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k =>
      (cw j k).continuousAt.norm.eventually (gt_mem_nhds ?_)
    change ‖W j k b‖ < ε
    simpa [W, hH, b, hw₀] using hε
  filter_upwards [comparison_height cu hu hε, comparison_height cg hg hε,
    comparison_height_eventually hW, comparison_height_eventually (hs ε hε)]
    with q h₁ h₂ h₃ h₄ t ht
  intro x U
  refine ⟨(h₁ t ht).1, (h₂ t ht).1, h₃ t ht, (h₁ t ht).2, (h₂ t ht).2, ?_, ?_, ?_⟩
  · intro y hy
    simp [U, u, hb _ y hy, x]
  · intro y z
    simp only [g, ContinuousMap.add_apply, add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add_left ((h₄ t ht).1 y z) _)
  · intro hjet
    refine ⟨?_, ?_⟩
    · simpa only [add_zero] using (((hj (x t)).add hjet).add (diskJet_const t))
    · have ha : ∀ᵐ y ∂diskVolume, ∀ j k,
          W j k (x t) y = H j k (x t) y + w j k q.1 y :=
        ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => Lp.coeFn_add _ _
      filter_upwards [ha, (h₄ t ht).2 t rfl] with y hy hy'
      simp only [U, u, g, ContinuousMap.add_apply, ContinuousMap.const_apply, hy]
      exact hy'

end RemovableSingularityLean.RemovalCriteria
