/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHWeakRuleBase
public import RemovableSingularityLean.LocalGeometry.NHBound
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two interior norms of a normal height

§2. Use the same sum convention as for the graph
estimate, with all ordered second partials. The Hessian entries are weak
derivatives of the classical first partials. The norm includes the actual
height without recentering.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

/-- Interior comparison and the sum of the Sobolev and Hölder norms.
The pointwise bounds also certify finiteness of the real suprema.
The entry indexed by `i,j` differentiates partial `i` in direction `j`. -/
@[expose] def nhHeightBound (h : E → ℝ) (r p γ C : ℝ) : Prop :=
  let V := ball (0 : E) r
  let μ := volume.restrict V
  let q := ENNReal.ofReal p
  let Y := fun i x => D h x (e i)
  (∀ x ∈ V, ContDiffAt ℝ 1 h x ∧ h 0 ≤ C * h x ∧ h x ≤ C * h 0) ∧
  nhBound V γ (C*h 0) h ∧ nhBound V γ (C*h 0) (D h) ∧
  MemLp h q μ ∧ (∀ i, MemLp (Y i) q μ) ∧
  ∃ Z : Fin 2 → Fin 2 → E → ℝ,
    (∀ i j, MemLp (Z i j) q μ) ∧
    (∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∀ i j, (∫ x in V, φ x * Y i x) = -(∫ x in V, D φ x (e i) * h x) ∧
        (∫ x in V, φ x * Z i j x) = -(∫ x in V, D φ x (e j) * Y i x)) ∧
    lpNorm h q μ + (∑ i, lpNorm (Y i) q μ) + (∑ i, ∑ j, lpNorm (Z i j) q μ) +
      (⨆ x : V, |h x|) + (⨆ x : V, ‖D h x‖) +
      (⨆ x : V, ⨆ y : V, ‖D h x - D h y‖ / dist (x : E) y ^ γ) ≤ C * h 0

theorem nh_norm_sum {r p γ K : ℝ} {h : E → ℝ} (hr : 0 < r)
    (hγ : 0 < γ) (hK : 0 < K) (h₀ : 0 < h 0) :
    let V := ball (0 : E) r
    let μ := volume.restrict V
    let q := ENNReal.ofReal p
    let Y := fun i x => D h x (e i)
    (∀ x ∈ V, ContDiffAt ℝ 1 h x ∧ h 0 ≤ K*h x) →
    nhBound V γ (K*h 0) h → nhBound V γ (K*h 0) (D h) →
    MemLp h q μ → lpNorm h q μ ≤ K*h 0 →
    (∀ i, nhWeakDisk r q (e i) h (Y i) ∧ lpNorm (Y i) q μ ≤ K*h 0) →
    ∀ Z : Fin 2 → Fin 2 → E → ℝ,
      (∀ i j, nhWeakDisk r q (e j) (Y i) (Z i j) ∧ lpNorm (Z i j) q μ ≤ K*h 0) →
      nhHeightBound h r p γ (10*K) := by
  intro V μ q Y hc hh hd hm hl hy Z hz
  have he : K ≤ 10*K := by linarith
  have hscale := mul_le_mul_of_nonneg_right he h₀.le
  refine ⟨?_,nh_mono hh hscale,nh_mono hd hscale,hm,fun i => (hy i).1.2.1,Z,fun i j => (hz i j).1.2.1,?_,?_⟩
  · intro x hx
    have hp := pos_of_mul_pos_right (h₀.trans_le (hc x hx).2) hK.le
    refine ⟨(hc x hx).1,(hc x hx).2.trans (mul_le_mul_of_nonneg_right he hp.le),?_⟩
    exact (le_abs_self _).trans ((by simpa only [Real.norm_eq_abs] using hh.1 x hx :
      |h x| ≤ K * h 0).trans hscale)
  · intro φ hφ hs ht i j
    exact ⟨(hy i).1.2.2 φ hφ hs ht,(hz i j).1.2.2 φ hφ hs ht⟩
  · let : Nonempty V := ⟨⟨0,mem_ball_self hr⟩⟩
    have hu : (⨆ x : V, |h x|) ≤ K*h 0 := ciSup_le fun x => by
      simpa only [Real.norm_eq_abs] using hh.1 x x.2
    have hv : (⨆ x : V, ‖D h x‖) ≤ K*h 0 := ciSup_le fun x => hd.1 x x.2
    have hw : (⨆ x : V, ⨆ y : V, ‖D h x - D h y‖ / dist (x : E) y ^ γ) ≤ K*h 0 := by
      refine ciSup_le fun x => ciSup_le fun y => ?_
      by_cases hxy : (x : E) = y
      · rw [hxy, dist_self, Real.zero_rpow hγ.ne', div_zero]
        exact (mul_pos hK h₀).le
      exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy) γ)).mpr (hd.2 x x.2 y y.2)
    simp only [Fin.sum_univ_two]
    linarith only [hl,(hy 0).2,(hy 1).2,(hz 0 0).2,(hz 0 1).2,(hz 1 0).2,(hz 1 1).2,hu,hv,hw]

end RemovableSingularityLean.LocalGeometry
