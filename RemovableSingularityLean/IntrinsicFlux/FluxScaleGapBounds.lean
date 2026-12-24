/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartHorizontalBounds
import RemovableSingularityLean.LocalGeometry.ChartScale
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Uniform ellipticity of the scaled gap integrands

§2 and §5. The position map preserves the closed ball of radius
three quarters and contracts every joint derivative slot, including
for negative scales. The vertical Hessian is unchanged.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric LocalGeometry
open scoped RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) (3/4)
local notation "V" => ball (0 : E3) (3/4)

private theorem flux_gap_compact {F : E3 × E3 → ℝ}
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 F (y,z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ n : E3, ‖n‖ = 1 →
      F (x,n) ≤ C ∧ 2 * ‖iteratedFDeriv ℝ 1 F (x,n)‖ +
        3 * ‖iteratedFDeriv ℝ 2 F (x,n)‖ + 4 * ‖iteratedFDeriv ℝ 3 F (x,n)‖ ≤ C := by
  let T := K ×ˢ sphere (0 : E3) 1
  have ht : IsCompact T := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hsub : K ⊆ U := closedBall_subset_ball (by norm_num)
  have hr (p : E3 × E3) (hp : p ∈ T) : ContDiffAt ℝ 3 F p :=
    hf _ (hsub hp.1) _ (norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp hp.2).trans_ne one_ne_zero))
  have hF : ContinuousOn F T := fun p hp => (hr p hp).continuousAt.continuousWithinAt
  have hd (j : ℕ) (hj : j ≤ 3) : ContinuousOn (fun p => ‖iteratedFDeriv ℝ j F p‖) T :=
    fun p hp => ((hr p hp).continuousAt_iteratedFDeriv
      (by exact_mod_cast hj)).norm.continuousWithinAt
  have hc₁ := ((hd 1 (by decide)).const_mul 2).add ((hd 2 (by decide)).const_mul 3)
  have hc := hF.sup (hc₁.add ((hd 3 le_rfl).const_mul 4))
  obtain ⟨C,hC⟩ := ht.bddAbove_image hc
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x hx n hn
  have h : (x,n) ∈ T := ⟨hx,mem_sphere_zero_iff_norm.mpr hn⟩
  exact max_le_iff.mp ((hC (mem_image_of_mem _ h)).trans (le_max_right _ _))

private theorem flux_gap_contract {F : E3 × E3 → ℝ} {c : E3} {τ : ℝ}
    {p : E3 × E3} {j : ℕ} (ht : |τ| ≤ 1)
    (hf : ContDiffAt ℝ 3 F (c + τ • p.1,p.2)) (hj : j ≤ 3) :
    ‖iteratedFDeriv ℝ j (chartScale F c τ) p‖ ≤
      ‖iteratedFDeriv ℝ j F (c + τ • p.1,p.2)‖ := by
  have hc : ‖chartScaleLinear τ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul,chartScaleLinear_apply,Prod.norm_def,Prod.norm_def,norm_smul,Real.norm_eq_abs]
    exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) ht) le_rfl
  rw [iteratedFDeriv_chartScale hf hj]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _)
    (by simpa using pow_le_one₀ (n := j) (norm_nonneg _) hc)

theorem flux_scale_gap_bounds {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ l' : ℝ, 0 < l' ∧ l' ≤ 1 ∧ ∀ {c : E3} {τ : ℝ}, ‖c‖ + |τ| / 2 ≤ 1 / 2 →
      let G := fun z : E3 × E3 => F (c + τ • z.1) z.2
      (∀ y ∈ V, ∀ z : E3, z ≠ 0 → ContDiffAt ℝ 3 G (y,z)) ∧
      ∀ y ∈ V, ∀ n : E3, ‖n‖ = 1 →
        (l' ≤ G (y,n) ∧ G (y,n) ≤ l'⁻¹) ∧
        mixed_derivatives_bounded (N := E3) (fun u v => G (u,v)) y n l'⁻¹ ∧
        ∀ w : E3, ⟪n,w⟫ = 0 →
          l' * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun z => G (y,z))) n w w := by
  obtain ⟨C,hC,hbound⟩ := flux_gap_compact hf
  let l' := min (min 1 l) C⁻¹
  have hl' : 0 < l' := lt_min (lt_min zero_lt_one hl) (inv_pos.mpr hC)
  have hle : l' ≤ l := (min_le_left _ _).trans (min_le_right _ _)
  have hi : C ≤ l'⁻¹ := (le_inv_comm₀ hC hl').mpr (min_le_right _ _)
  refine ⟨l',hl',(min_le_left _ _).trans (min_le_left _ _),?_⟩
  intro c τ h G
  have ht : |τ| ≤ 1 := by linarith only [h,norm_nonneg c]
  have hK (y : E3) (hy : y ∈ V) : c + τ • y ∈ K := by
    refine mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans ?_)
    rw [norm_smul,Real.norm_eq_abs]
    have hm := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le (abs_nonneg τ)
    linarith only [hm,h,ht]
  have hsub : K ⊆ U := closedBall_subset_ball (by norm_num)
  have hreg (y : E3) (hy : y ∈ V) (z : E3) (hz : z ≠ 0) : ContDiffAt ℝ 3 G (y,z) :=
    contDiffAt_chartScale (F := Function.uncurry F) (x₀ := c) (t := τ) (p := (y,z))
      (hf _ (hsub (hK y hy)) _ hz)
  refine ⟨hreg,?_⟩
  intro y hy n hn
  have hx := hsub (hK y hy)
  have hn' := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  obtain ⟨hu,hd⟩ := hbound _ (hK y hy) n hn
  refine ⟨⟨hle.trans (hb _ hx n hn),hu.trans hi⟩,
    mixed_derivatives_bounded_of_iteratedFDeriv (F := G) (hreg y hy n hn') ?_,
    fun w hw => (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans (hell _ hx n hn w hw)⟩
  have hD (j : ℕ) (hj : j ≤ 3) :=
    flux_gap_contract (c := c) (p := (y,n)) ht (hf _ hx n hn') hj
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hD 1 (by decide)) (by norm_num))
    (mul_le_mul_of_nonneg_left (hD 2 (by decide)) (by norm_num)))
    (mul_le_mul_of_nonneg_left (hD 3 le_rfl) (by norm_num))).trans (hd.trans hi)

end RemovableSingularityLean.IntrinsicFlux
