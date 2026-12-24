/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBWeak
import RemovableSingularityLean.LocalGeometry.JOWeakTest
import RemovableSingularityLean.LocalGeometry.GBEnergy
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Interior norms of the difference of two graphs

§2. All ordered coordinate derivatives are measured in
the same disk. The first and second classical derivatives agree
with the weak ones against compactly supported tests.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology
open scoped ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

/-- Componentwise bounds through order two in Lᵖ and order one in C^{1,γ}.
The height itself is included without subtracting its value at the center. -/
@[expose] def dtNormBound (v : E → ℝ) (r p γ L : ℝ) : Prop :=
  let U := ball (0 : E) r
  let μ := volume.restrict U
  let q := ENNReal.ofReal p
  (∀ x ∈ U, |v x| ≤ L ∧ ‖D v x‖ ≤ L) ∧
  (∀ x ∈ U, ∀ y ∈ U, ‖D v x - D v y‖ ≤ L * dist x y ^ γ) ∧
  MemLp v q μ ∧ lpNorm v q μ ≤ L ∧
  ∀ i j : Fin 2,
    let P := fun x => D v x (e j)
    let H := fun x => D (D v) x (e i) (e j)
    MemLp P q μ ∧ lpNorm P q μ ≤ L ∧ MemLp H q μ ∧ lpNorm H q μ ≤ L

theorem dt_norm_weak {r : ℝ} {v φ : E → ℝ}
    (hc : ∀ x ∈ ball (0 : E) r, ContDiffAt ℝ 2 v x)
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (ht : tsupport φ ⊆ ball 0 r) (i j : Fin 2) :
    (∫ x in ball 0 r, φ x * D v x (e j)) = -(∫ x in ball 0 r, D φ x (e j) * v x) ∧
    (∫ x in ball 0 r, φ x * D (D v) x (e i) (e j)) =
      -(∫ x in ball 0 r, D φ x (e i) * D v x (e j)) := by
  refine ⟨jo_disk_ibp (fun x hx => (hc x hx).of_le (by decide)) (e j) hφ hs ht, ?_⟩
  have hd := fun x hx => graphbound_gradient_at (hc x hx) (e j)
  refine Eq.trans ?_ (jo_disk_ibp (fun x hx => (hd x hx).1) (e i) hφ hs ht)
  exact setIntegral_congr_fun measurableSet_ball fun x hx => congrArg (φ x * ·) ((hd x hx).2 _).symm

private theorem dt_lp_smul {f : E → ℝ} {q : ENNReal} {μ : Measure E} {C B : ℝ} (hB : 0 < B)
    (hf : MemLp f q μ) (hc : lpNorm f q μ ≤ C) :
    MemLp (B • f) q μ ∧ lpNorm (B • f) q μ ≤ C * B := by
  refine ⟨hf.const_smul B, ?_⟩
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hB.le, mul_comm C]
  exact mul_le_mul_of_nonneg_left hc hB.le

/-- Linearity in the height scale. -/
theorem dt_norm_smul {r p γ C B : ℝ} {v : E → ℝ}
    (hB : 0 < B) (h : dtNormBound v r p γ C) : dtNormBound (B • v) r p γ (C * B) := by
  obtain ⟨h₀,h₁,hv,hv',h₂⟩ := h
  have hs : D (D (B • v)) = B • D (D v) := by
    rw [fderiv_const_smul_field]
    exact fderiv_const_smul_field (f := D v) B
  obtain ⟨hvB,hvB'⟩ := dt_lp_smul hB hv hv'
  refine ⟨?_, ?_, hvB, hvB', ?_⟩
  · intro x hx
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hB, fderiv_const_smul_field,
      Pi.smul_apply, norm_smul, Real.norm_of_nonneg hB.le, mul_comm C]
    exact ⟨mul_le_mul_of_nonneg_left (h₀ x hx).1 hB.le,
      mul_le_mul_of_nonneg_left (h₀ x hx).2 hB.le⟩
  · intro x hx y hy
    rw [fderiv_const_smul_field, Pi.smul_apply, Pi.smul_apply, ← smul_sub,
      norm_smul, Real.norm_of_nonneg hB.le, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h₁ x hx y hy) hB.le
  · intro i j
    obtain ⟨hp,hp',hh,hh'⟩ := h₂ i j
    obtain ⟨hpB,hpB'⟩ := dt_lp_smul hB hp hp'
    obtain ⟨hhB,hhB'⟩ := dt_lp_smul hB hh hh'
    rw [hs, fderiv_const_smul_field]
    exact ⟨hpB,hpB',hhB,hhB'⟩

end RemovableSingularityLean.LocalGeometry
