/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPeakDisk
import RemovableSingularityLean.IntrinsicFlux.FluxPeakScale
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A lower bound on a disk near a large Hessian

§5. Normalize the equation by the Hessian size at the
weighted maximum. When this dominates the scale in the source term,
the normalized equation has a common interior modulus. It gives a
disk whose radius times the Hessian lower bound controls the original
central size times the original radius.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology LocalGeometry
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ

theorem flux_peak_linear {ν K : ℝ} (hν : 0 < ν) (hK : 2 ≤ K) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧
    ∀ {R t : ℝ}, 0 < R → R ≤ 1 → 0 < t →
    ∀ (A : Plane → Mat) (f u : Plane → ℝ),
      (∀ y ∈ ball 0 R, ContDiffAt ℝ 2 u y) →
      (∀ y ∈ ball 0 R, ∀ i j, A y i j = A y j i ∧ |A y i j| ≤ K) →
      (∀ y ∈ ball 0 R, ∀ v : Plane,
        ν * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, A y i j * v i * v j) →
      (∀ y ∈ ball 0 R, ∀ z ∈ ball 0 R, ∀ i j, |A y i j - A z i j| ≤ K * dist y z) →
      (∀ y ∈ ball 0 R, ∀ z ∈ ball 0 R, |f y - f z| ≤ t * (K * dist y z)) →
      (∀ y ∈ ball 0 R, (∑ i, ∑ j, A y i j * D (D u) y (e i) (e j)) = f y) →
      t ≤ ‖D (D u) 0‖ →
      ∃ (x : Plane) (r : ℝ), 0 < r ∧ r ≤ R ∧
        R * ‖D (D u) 0‖ ≤ 4 * (r * ‖D (D u) x‖) ∧
        ∀ y ∈ ball x (a*r), y ∈ ball 0 R ∧ ‖D (D u) x‖ / 2 ≤ ‖D (D u) y‖ := by
  have hk : 0 < K := lt_of_lt_of_le zero_lt_two hK
  obtain ⟨C,hC,hlin⟩ := graphbound_linear_interior (R := 1) (r := 1/2) (p := 2) (γ := 1/2)
    (by norm_num) (by norm_num) hν hk (by norm_num) (by norm_num) (by norm_num)
  have hcont : ContinuousAt (fun a : ℝ => C * Real.sqrt a) 0 :=
    continuousAt_const.mul Real.continuous_sqrt.continuousAt
  have hev : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a < 1 / 2 ∧ C * Real.sqrt a < 1 / 2 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
      mem_nhdsWithin_of_mem_nhds (hcont.eventually (gt_mem_nhds
        (by norm_num : C * Real.sqrt 0 < 1/2)))] with a ha hb hc
    exact ⟨ha,hb,hc⟩
  obtain ⟨a,ha,ha',haC⟩ := hev.exists
  refine ⟨a,ha,ha'.le,?_⟩
  intro R t hR hR' ht A f u hc hs he hA hf heq hu
  obtain ⟨x,r,hr,hr',hx,hp,hb⟩ := flux_peak_disk hR hc (ht.trans_le hu)
  let H := ‖D (D u) x‖
  have htH : t ≤ H := hu.trans hx
  have hH := ht.trans_le htH
  let α := fun y : Plane => x + r • y
  have hα (y z : Plane) : dist (α y) (α z) ≤ dist y z := by
    unfold α
    rw [dist_eq_norm,dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,norm_smul_of_nonneg hr.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (hr'.trans hR')
  have hmem (y) (hy : y ∈ ball (0:Plane) 1) : α y ∈ ball x r := by
    rw [mem_ball,dist_eq_norm,show α y - x = r • y by simp [α],norm_smul_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hy)
  have hsub := fun y hy => (hb _ (hmem y hy)).1
  obtain ⟨v,hv⟩ := flux_peak_scale u x hr hH
  have hv' (y) (hy : y ∈ ball (0:Plane) 1) := hv y (hc _ (hsub y hy))
  have hnorm (y) (hy : y ∈ ball (0:Plane) 1) :
      ‖D (D v) y‖ = H⁻¹ * ‖D (D u) (α y)‖ := by
    rw [(hv' y hy).2]
    exact norm_smul_of_nonneg (inv_nonneg.mpr hH.le) (D (D u) (α y))
  have hvb (y) (hy : y ∈ ball (0:Plane) 1) : ‖D (D v) y‖ ≤ K := by
    rw [hnorm y hy,inv_mul_le_iff₀ hH,mul_comm H]
    exact (hb _ (hmem y hy)).2.trans (mul_le_mul_of_nonneg_right hK hH.le)
  have hsol := hlin (fun y => A (α y)) (fun y => H⁻¹ * f (α y)) v
    (fun y hy => (hv' y hy).1) hvb (fun y hy => hs _ (hsub y hy))
    (fun y hy => he _ (hsub y hy)) (fun y hy z hz i j =>
      (hA _ (hsub y hy) _ (hsub z hz) i j).trans (mul_le_mul_of_nonneg_left (hα y z) hk.le))
  have hosc : ∀ y ∈ ball (0:Plane) (1/2),
      ‖D (D v) y - D (D v) 0‖ ≤ C * Real.sqrt ‖y‖ := by
    have h := hsol (by
      intro y hy z hz
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hH), inv_mul_le_iff₀ hH]
      exact (hf _ (hsub y hy) _ (hsub z hz)).trans (mul_le_mul htH
        (mul_le_mul_of_nonneg_left (hα y z) hk.le) (by positivity) hH.le)) (by
      intro y hy
      rw [(hv' y hy).2,← heq _ (hsub y hy),Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [smul_apply,smul_eq_mul,α,mul_left_comm])
    intro y hy
    rw [Real.sqrt_eq_rpow,← dist_zero_right y]
    exact h.1 y hy 0 (mem_ball_self (by norm_num))
  refine ⟨x,r,hr,hr',hp,?_⟩
  intro y hy
  let z := r⁻¹ • (y - x)
  have hz : ‖z‖ < a := by
    rw [mem_ball,dist_eq_norm, mul_comm] at hy
    unfold z
    rwa [norm_smul_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_lt_iff₀ hr]
  have hz' := mem_ball_zero_iff.mpr (hz.trans ha')
  have hz₁ : z ∈ ball (0:Plane) 1 := ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) hz'
  have hei : α z = y := by simp [α,z,smul_inv_smul₀ hr.ne']
  have hdiff := (hosc z hz').trans ((mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt hz.le) hC).trans haC.le)
  have hv0 : ‖D (D v) 0‖ = 1 := by
    rw [hnorm 0 (mem_ball_self zero_lt_one), show α 0 = x by simp [α]]
    exact inv_mul_cancel₀ hH.ne'
  have hh := norm_sub_norm_le (D (D v) 0) (D (D v) z)
  rw [norm_sub_rev,hv0,hnorm z hz₁,hei] at hh
  have hlo : 1/2 ≤ H⁻¹ * ‖D (D u) y‖ := by linarith only [hdiff,hh]
  rw [le_inv_mul_iff₀ hH,← div_eq_mul_one_div] at hlo
  exact ⟨hei ▸ hsub z hz₁,hlo⟩

end RemovableSingularityLean.IntrinsicFlux
