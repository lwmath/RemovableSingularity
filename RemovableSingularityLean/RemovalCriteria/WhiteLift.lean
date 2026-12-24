/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.NormalCharts
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Local lifts to the normalized surface in White's criterion

§2 and §3. Use orthogonal projection onto the tangent plane at
the center. Where a unit normal differs from its initial value by less
than 1/2, projection locally admits a C² inverse of speed at most two.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {S : Set E3} {x n m v : E3} {f : E3 → ℝ} {i : Plane →ₗᵢ[ℝ] E3}

local notation "Q" => i.toContinuousLinearMap.adjoint

/-- The projection associated with an orthonormal tangent frame has
Lipschitz constant one, as needed in the integral lower bound. -/
theorem white_projection_lipschitz (j : Plane →ₗᵢ[ℝ] E3) :
    LipschitzWith 1 j.toContinuousLinearMap.adjoint := by
  refine j.toContinuousLinearMap.adjoint.lipschitzWith.weaken ?_
  change ‖j.toContinuousLinearMap.adjoint‖₊ ≤ 1
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, ContinuousLinearMap.adjoint.norm_map]
  exact j.norm_toContinuousLinearMap_le

/-- Orthogonal decomposition into the two coordinates and the normal line. -/
theorem white_projection_split (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ a, i a = w) (w : E3) :
    i (Q w) = w - ⟪n, w⟫ • n := by
  obtain ⟨a, ha⟩ := (hi (w - ⟪n, w⟫ • n)).mp (by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn,
      one_pow, mul_one, sub_self])
  refine Eq.trans (congrArg i ?_) ha
  apply ext_inner_right ℝ
  intro b
  rw [ContinuousLinearMap.adjoint_inner_left, ← i.inner_map_map a b, ha,
    inner_sub_left, real_inner_smul_left, (hi _).mpr ⟨b, rfl⟩, mul_zero, sub_zero]
  rfl

/-- On tangent vectors to a nearby plane the inverse norm is at most two. -/
theorem white_projection_lower (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ a, i a = w)
    (hclose : ‖n - m‖ ≤ 1 / 2) (hv : ⟪m, v⟫ = 0) :
    ‖v‖ ≤ 2 * ‖Q v‖ := by
  have hh := (abs_real_inner_le_norm (n - m) v).trans
    (mul_le_mul_of_nonneg_right hclose (norm_nonneg v))
  rw [inner_sub_left, hv, sub_zero] at hh
  have ht := norm_add_le (i (Q v)) (⟪n, v⟫ • n)
  rw [i.norm_map, white_projection_split hn hi, sub_add_cancel,
    norm_smul, hn, Real.norm_eq_abs, mul_one] at ht
  linarith

private theorem white_project_bijective (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ a, i a = w)
    (hclose : ‖n - m‖ ≤ 1 / 2) (ht : ∀ v, fderiv ℝ f x v = 0 → ⟪m, v⟫ = 0) :
    Function.Bijective ((fderiv ℝ f x).prod Q) := by
  let L := ((fderiv ℝ f x).prod Q).toLinearMap
  have hd : Module.finrank ℝ E3 = Module.finrank ℝ (ℝ × Plane) := by
    simp [E3, Module.finrank_prod]
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hz : Q w = 0 := congrArg Prod.snd hw
    have hl := white_projection_lower hn hi hclose (ht w (congrArg Prod.fst hw))
    rw [hz, norm_zero, mul_zero] at hl
    exact norm_le_zero_iff.mp hl
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) hd).mp hinj⟩

/-- In a neighborhood of a point with small normal tilt, a single local
inverse over the original tangent plane recovers all nearby surface
points. Its first derivative is bounded throughout a neighborhood. -/
theorem white_local_lift (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ a, i a = w) (hx : x ∈ S)
    (hf : defines_surface_at 2 f S x) {d : E3 → E3}
    (hd : ContinuousAt d x) (hclose : ‖n - d x‖ < 1 / 2)
    (ht : ∀ᶠ y in 𝓝 x, ∀ v, fderiv ℝ f y v = 0 → ⟪d y, v⟫ = 0) :
    ∃ φ : Plane → E3, φ (Q x) = x ∧
      (∀ᶠ y in 𝓝 x, y ∈ S → φ (Q y) = y) ∧
      ∀ᶠ a in 𝓝 (Q x), ContDiffAt ℝ 2 φ a ∧ φ a ∈ S ∧ Q (φ a) = a ∧
        ‖fderiv ℝ φ a‖ ≤ 2 := by
  let F : E3 → ℝ × Plane := fun y => (f y, Q y)
  let L := (LinearEquiv.ofBijective ((fderiv ℝ f x).prod Q).toLinearMap
    (white_project_bijective hn hi hclose.le ht.self_of_nhds)).toContinuousLinearEquiv
  have hc : ContDiffAt ℝ 2 f x := hf.1.contDiffAt
  have hF : ContDiffAt ℝ 2 F x := hc.prodMk (Q).contDiff.contDiffAt
  have hL : HasFDerivAt F (L : E3 →L[ℝ] ℝ × Plane) x :=
    (hc.differentiableAt (by norm_num)).hasFDerivAt.prodMk (Q).hasFDerivAt
  have h2 : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hstrict := hF.hasStrictFDerivAt hL h2
  let G := hF.localInverse hL h2
  let φ : Plane → E3 := fun a => G (0, a)
  have he : F x = (0, Q x) := Prod.ext (hf.2.2.self_of_nhds.mp hx) rfl
  have hg : ContDiffAt ℝ 2 G (0, Q x) := he ▸ hF.to_localInverse hL h2
  have hφ : ContDiffAt ℝ 2 φ (Q x) :=
    hg.comp _ (f := Prod.mk 0) (contDiffAt_const.prodMk contDiffAt_id)
  have hφx : φ (Q x) = x := by
    unfold φ
    rw [← he]
    exact hF.localInverse_apply_image hL h2
  refine ⟨φ, hφx, ?_, ?_⟩
  · filter_upwards [hf.2.2, hstrict.eventually_left_inverse] with y hy hy' hs
    change G (f y, Q y) = y at hy'
    rw [hy.mp hs] at hy'
    exact hy'
  have hright : ∀ᶠ z in 𝓝 (0, Q x), F (G z) = z := he ▸ hstrict.eventually_right_inverse
  have hval := (continuous_const.prodMk continuous_id |>.tendsto (Q x)).eventually hright
  have hzero : f ∘ φ =ᶠ[𝓝 (Q x)] fun _ => 0 :=
    hval.mono fun _ hy => congrArg Prod.fst hy
  have hproj : Q ∘ φ =ᶠ[𝓝 (Q x)] id := hval.mono fun _ hy => congrArg Prod.snd hy
  have hlim : Tendsto φ (𝓝 (Q x)) (𝓝 x) := by
    simpa only [hφx] using hφ.continuousAt.tendsto
  have hnear : ∀ᶠ y in 𝓝 x, ‖n - d y‖ < 1 / 2 :=
    (continuousAt_const.sub hd).norm.eventually (gt_mem_nhds hclose)
  filter_upwards [hφ.eventually (by norm_num), hlim.eventually hf.2.2, hzero,
    hproj, hlim.eventually ht, hlim.eventually hnear, hlim.eventually (hc.eventually (by norm_num)),
    hzero.fderiv (𝕜 := ℝ), hproj.fderiv (𝕜 := ℝ)] with a ha hS hz hq hta hm hfa hdz hdq
  refine ⟨ha, hS.mpr hz, hq, ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_⟩
  intro v
  have hda := ha.differentiableAt h2
  rw [fderiv_comp _ (hfa.differentiableAt h2) hda, fderiv_const_apply] at hdz
  rw [fderiv_comp _ (Q).differentiableAt hda, (Q).fderiv, fderiv_id] at hdq
  have hv : Q (fderiv ℝ φ a v) = v := DFunLike.congr_fun hdq v
  have hl := white_projection_lower hn hi hm.le
    (hta (fderiv ℝ φ a v) (DFunLike.congr_fun hdz v))
  rwa [hv] at hl

end RemovableSingularityLean.RemovalCriteria
