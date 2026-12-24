/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Joint derivative bounds near the unit normal bundle

§1 and §2. In Euclidean coordinates, positive homogeneity
transfers unit-normal estimates to the annulus containing the area vectors.
The input here consists of bounds on the joint Fréchet derivatives. Relating
these to the mixed horizontal derivatives in (H2) is a separate chart estimate.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology
open scoped ContDiff

/-- Each slot of the derivative receives the same fixed linear map. -/
private theorem derivative_bound_of_local_scaling {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {s : Set E} {A : E →L[ℝ] E} {p : E} {r L : ℝ}
    (hs : IsOpen s) (hp : A p ∈ s) (hf : ContDiffOn ℝ 3 f s)
    (he : f =ᶠ[𝓝 p] r • (f ∘ A)) (hr : 0 ≤ r) (hr' : r ≤ 2) (hA : ‖A‖ ≤ 2)
    (k : ℕ) (hk : k ≤ 3) (hu : ‖iteratedFDeriv ℝ k f (A p)‖ ≤ L) :
    ‖iteratedFDeriv ℝ k f p‖ ≤ 16 * L := by
  have hk' : (k : ℕ∞ω) ≤ 3 := by exact_mod_cast hk
  have ho := hs.preimage A.continuous
  have hc := ((hf.comp_continuousLinearMap A).contDiffAt
    (ho.mem_nhds (show p ∈ A ⁻¹' s from hp))).of_le hk'
  have hcomp := A.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn ho.uniqueDiffOn hp hk'
  rw [iteratedFDerivWithin_of_isOpen k ho (show p ∈ A ⁻¹' s from hp),
    iteratedFDerivWithin_of_isOpen k hs hp] at hcomp
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_const_smul_apply hc,
    norm_smul, Real.norm_of_nonneg hr, hcomp]
  have hM := (iteratedFDeriv ℝ k f (A p)).norm_compContinuousLinearMap_le (fun _ => A)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hM
  have hpow : ‖A‖ ^ k ≤ (2 : ℝ) ^ 3 :=
    (pow_le_pow_left₀ (norm_nonneg _) hA k).trans (pow_le_pow_right₀ (by norm_num) hk)
  calc
    _ ≤ 2 * (L * 2 ^ 3) :=
      mul_le_mul hr' (hM.trans (mul_le_mul hu hpow (pow_nonneg (norm_nonneg _) _)
        ((norm_nonneg _).trans hu))) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

/-- In a chart, extend the three unit-normal derivative bounds to all normals
of length between 1/2 and 2. The rescaling fixes the position variable.
The factor 16 is uniform in the chart point and in the derivative order. -/
theorem gap_derivative_bounds_of_homogeneous {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {U : Set W} {G : W × W → ℝ} {x q : W} {L : ℝ}
    (hU : IsOpen U) (hx : x ∈ U)
    (hhom : ∀ y ∈ U, ∀ n : W, ∀ r : ℝ, 0 < r → G (y, r • n) = r * G (y, n))
    (hreg : ∀ y ∈ U, ∀ n : W, n ≠ 0 → ContDiffAt ℝ 3 G (y, n))
    (hunit : ∀ n : W, ‖n‖ = 1 → ‖fderiv ℝ G (x, n)‖ ≤ L ∧
      ‖fderiv ℝ (fderiv ℝ G) (x, n)‖ ≤ L ∧
      ‖iteratedFDeriv ℝ 3 G (x, n)‖ ≤ L)
    (hqlo : 1 / 2 ≤ ‖q‖) (hqhi : ‖q‖ ≤ 2) :
    ‖fderiv ℝ G (x, q)‖ ≤ 16 * L ∧
    ‖fderiv ℝ (fderiv ℝ G) (x, q)‖ ≤ 16 * L ∧
    ‖iteratedFDeriv ℝ 3 G (x, q)‖ ≤ 16 * L := by
  have hq : 0 < ‖q‖ := lt_of_lt_of_le (by norm_num) hqlo
  -- Freeze the scale at q before differentiating in both variables.
  let A := (ContinuousLinearMap.fst ℝ W W).prod (‖q‖⁻¹ • ContinuousLinearMap.snd ℝ W W)
  have hA : ‖A‖ ≤ 2 := by
    have hinv : ‖q‖⁻¹ ≤ 2 := by
      rw [← one_div]
      exact (one_div_le hq (by norm_num)).2 hqlo
    unfold A
    rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hq.le)]
    exact max_le ((ContinuousLinearMap.norm_fst_le ℝ W W).trans (by norm_num))
      ((mul_le_of_le_one_right (inv_nonneg.mpr hq.le)
        (ContinuousLinearMap.norm_snd_le ℝ W W)).trans hinv)
  have hn : ‖‖q‖⁻¹ • q‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq.le), inv_mul_cancel₀ hq.ne']
  let s := U ×ˢ ({0} : Set W)ᶜ
  have hs : IsOpen s := hU.prod isClosed_singleton.isOpen_compl
  have hp : A (x, q) ∈ s :=
    ⟨hx, norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)⟩
  have hf : ContDiffOn ℝ 3 G s := hs.contDiffOn_iff.mpr fun z hz => hreg z.1 hz.1 z.2 hz.2
  have he : G =ᶠ[𝓝 (x, q)] ‖q‖ • (G ∘ A) := by
    have hbase : ∀ᶠ z : W × W in 𝓝 (x, q), z.1 ∈ U :=
      continuous_fst.continuousAt.eventually (hU.eventually_mem hx)
    filter_upwards [hbase] with z hz
    change G (z.1, z.2) = ‖q‖ * G (z.1, ‖q‖⁻¹ • z.2)
    simpa only [smul_inv_smul₀ hq.ne'] using hhom z.1 hz (‖q‖⁻¹ • z.2) ‖q‖ hq
  obtain ⟨h₁, h₂, h₃⟩ := hunit _ hn
  have bound := derivative_bound_of_local_scaling (L := L) hs hp hf he hq.le hqhi hA
  have b₁ := bound 1 (by decide)
  have b₂ := bound 2 (by decide)
  have b₃ := bound 3 (by decide)
  simp only [← norm_iteratedFDeriv_fderiv (n := 1),
    norm_iteratedFDeriv_one] at b₁ b₂
  exact ⟨b₁ h₁, b₂ h₂, b₃ h₃⟩

end RemovableSingularityLean.LocalGeometry
