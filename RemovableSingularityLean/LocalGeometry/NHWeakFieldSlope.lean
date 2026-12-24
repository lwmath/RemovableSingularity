/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHWeakFieldEstimate
public import RemovableSingularityLean.LocalGeometry.NHFieldCompose
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A uniform weak estimate for a smooth function of the slope

§2. The two coefficient fields in the weak derivative rule have
uniform bounds because their first derivatives factor through the
bounded graph jet. Only the graph, never its Hessian, is differentiated
twice classically.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Dual" => E →L[ℝ] ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem nh_weak_field_slope {F : E → V} (hF : ContDiff ℝ 3 F)
    {r B C : ℝ} (hr : r < 1) (hB : 0 < B) (hC : 0 < C) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    ∃ K : ℝ, 0 < K ∧ ∀ (u : E → ℝ) (g : Fin 2 → Fin 2 → Fin 2 → E → ℝ),
      let U := ball (0 : E) r
      let μ := volume.restrict U
      let H := fun i j x => D (D u) x (e i) (e j)
      let N := fun x => F (gradient u x)
      (∀ x ∈ ball (0 : E) 1, ContDiffAt ℝ 2 u x) →
      nhBound U (1/2) B (fun x => (D u x, D (D u) x)) →
      (∀ i j k, MemLp (H i j) q μ ∧ MemLp (g i j k) q μ ∧
        lpNorm (H i j) q μ ≤ C ∧ lpNorm (g i j k) q μ ≤ C) →
      (∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
        ∀ i j k, (∫ x in U, g i j k x * φ x) = -(∫ x in U, H i j x * D φ x (e k))) →
      ∃ T : Fin 2 → Fin 2 → E → V, ∀ i k, MemLp (T i k) q μ ∧ lpNorm (T i k) q μ ≤ K ∧
        ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
          (∫ x in U, φ x • T i k x) = -(∫ x in U, D φ x (e k) • D N x (e i)) := by
  let A := fun j (p : Dual) => D F ((toDual ℝ E).symm p) (e j)
  have hc (j) : ContDiff ℝ 2 (A j) :=
    ((hF.fderiv_right (m := 2) le_rfl).comp (toDual ℝ E).symm.contDiff).clm_apply
      contDiff_const
  choose M hM hcoeff using fun j => nh_field_compose (hc j) hB
  let P := M 0 + M 1
  have hp : 0 < P := add_pos (hM 0) (hM 1)
  have hmp (j) : M j ≤ P := by
    have h := Finset.single_le_sum (f := M) (fun j _ => (hM j).le) (Finset.mem_univ j)
    rwa [Fin.sum_univ_two] at h
  refine ⟨4 * P * C,by positivity,?_⟩
  intro u g U μ H N hu hj hg hw
  let L := fun j x => D F (gradient u x) (e j)
  let T := fun i k x => ∑ j, (g i j k x • L j x + H i j x • D (L j) x (e k))
  obtain ⟨_,hchain⟩ := jo_weak_slope hr hq hu (fun i j k => (hg i j k).2.1) hw
    (hF.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3))
  have hl (j k) (x) (hx : x ∈ U) : ‖L j x‖ ≤ P ∧ ‖D (L j) x (e k)‖ ≤ P := by
    obtain ⟨_,h₀,h₁⟩ := hcoeff j U (1/2) u
      (fun z hz => hu z (ball_subset_ball hr.le hz)) hj
    refine ⟨(h₀.1 x hx).trans (hmp j),?_⟩
    have hd : ‖D (L j) x‖ ≤ M j := h₁.1 x hx
    simpa only [(e).orthonormal.1 k, mul_one] using
      (D (L j) x).le_of_opNorm_le (hd.trans (hmp j)) (e k)
  refine ⟨T,?_⟩
  intro i k
  obtain ⟨_,ht,hw'⟩ := hchain i k
  exact ⟨ht,nh_weak_field_estimate hq hp (fun j => g i j k) (H i) L
    (fun j x => D (L j) x (e k)) (fun j => hg i j k) (fun j => hl j k) ht,
    fun φ hφ hs ht => (hw' φ hφ hs ht).2⟩

end RemovableSingularityLean.LocalGeometry
