/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.NormNum

/-!
# Joint derivative estimates for normals of length at least one

§2. At each graph jet, the fixed dilation normalizing
the area vector is a contraction for the product norm. This gives
joint derivative estimates for every slope bound.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology
open scoped ContDiff

private theorem slope_dilation_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : E → ℝ} {s : Set E} {A : E →L[ℝ] E} {p : E} {r : ℝ}
    (hs : IsOpen s) (hp : A p ∈ s) (hf : ContDiffOn ℝ 3 G s)
    (he : G =ᶠ[𝓝 p] r • (G ∘ A)) (hr : 0 ≤ r) (hA : ‖A‖ ≤ 1) (k : ℕ) (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k G p‖ ≤ r * ‖iteratedFDeriv ℝ k G (A p)‖ := by
  have hk' : (k : ℕ∞ω) ≤ 3 := by exact_mod_cast hk
  have ho := hs.preimage A.continuous
  have hc := ((hf.comp_continuousLinearMap A).contDiffAt
    (ho.mem_nhds (show p ∈ A ⁻¹' s from hp))).of_le hk'
  have hcomp := A.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn ho.uniqueDiffOn hp hk'
  rw [iteratedFDerivWithin_of_isOpen k ho (show p ∈ A ⁻¹' s from hp),
    iteratedFDerivWithin_of_isOpen k hs hp] at hcomp
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_const_smul_apply hc,
    norm_smul, Real.norm_of_nonneg hr, hcomp]
  have hM := (iteratedFDeriv ℝ k G (A p)).norm_compContinuousLinearMap_le (fun _ => A)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hM
  exact mul_le_mul_of_nonneg_left (hM.trans (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hA))) hr

/-- Only the bounds for orders two and three are needed for the
nondivergence equation. -/
theorem slope_joint_derivatives {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {U : Set W} {G : W × W → ℝ} {x q : W} {L R : ℝ}
    (hU : IsOpen U) (hx : x ∈ U)
    (hhom : ∀ y ∈ U, ∀ n : W, ∀ r : ℝ, 0 < r → G (y, r • n) = r * G (y, n))
    (hreg : ∀ y ∈ U, ∀ n : W, n ≠ 0 → ContDiffAt ℝ 3 G (y, n))
    (hunit : ∀ n : W, ‖n‖ = 1 →
      ‖fderiv ℝ (fderiv ℝ G) (x, n)‖ ≤ L ∧ ‖iteratedFDeriv ℝ 3 G (x, n)‖ ≤ L)
    (hqlo : 1 ≤ ‖q‖) (hqhi : ‖q‖ ≤ R) :
    ‖fderiv ℝ (fderiv ℝ G) (x, q)‖ ≤ R * L ∧
    ‖iteratedFDeriv ℝ 3 G (x, q)‖ ≤ R * L := by
  have hq : 0 < ‖q‖ := one_pos.trans_le hqlo
  let A := (ContinuousLinearMap.fst ℝ W W).prod (‖q‖⁻¹ • ContinuousLinearMap.snd ℝ W W)
  have hA : ‖A‖ ≤ 1 := by
    unfold A
    rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hq.le)]
    exact max_le (ContinuousLinearMap.norm_fst_le ℝ W W)
      ((mul_le_of_le_one_right (inv_nonneg.mpr hq.le)
        (ContinuousLinearMap.norm_snd_le ℝ W W)).trans (inv_le_one_of_one_le₀ hqlo))
  have hn : ‖‖q‖⁻¹ • q‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq.le), inv_mul_cancel₀ hq.ne']
  let s := U ×ˢ ({0} : Set W)ᶜ
  have hs : IsOpen s := hU.prod isClosed_singleton.isOpen_compl
  have hp : A (x, q) ∈ s := ⟨hx, norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)⟩
  have hf : ContDiffOn ℝ 3 G s := hs.contDiffOn_iff.mpr fun z hz => hreg z.1 hz.1 z.2 hz.2
  have he : G =ᶠ[𝓝 (x, q)] ‖q‖ • (G ∘ A) := by
    have hbase : ∀ᶠ z : W × W in 𝓝 (x, q), z.1 ∈ U :=
      continuous_fst.continuousAt.eventually (hU.eventually_mem hx)
    filter_upwards [hbase] with z hz
    change G (z.1, z.2) = ‖q‖ * G (z.1, ‖q‖⁻¹ • z.2)
    simpa only [smul_inv_smul₀ hq.ne'] using hhom z.1 hz (‖q‖⁻¹ • z.2) ‖q‖ hq
  obtain ⟨h₂, h₃⟩ := hunit _ hn
  have bound := slope_dilation_bound hs hp hf he hq.le hA
  have b₂ := bound 2 (by decide)
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one,
    ← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at b₂
  exact ⟨b₂.trans (mul_le_mul hqhi h₂ (norm_nonneg _) (hq.le.trans hqhi)),
    (bound 3 (by decide)).trans (mul_le_mul hqhi h₃ (norm_nonneg _) (hq.le.trans hqhi))⟩

end RemovableSingularityLean.LocalGeometry
