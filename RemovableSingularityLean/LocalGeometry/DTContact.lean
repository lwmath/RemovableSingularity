/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import RemovableSingularityLean.RemovalCriteria.BarrierContact
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elliptic contact in a planar disk

§2. At an interior maximum of the comparison function minus the
solution, the first derivatives agree and the elliptic traces are ordered.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff


local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

private theorem dt_negative_form {ν : ℝ} {A : Mat} (hν : 0 < ν)
    (hs : A 1 0 = A 0 1)
    (he : ∀ z : E, ν * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, A i j * z i * z j)
    (Q : E →L[ℝ] E →L[ℝ] ℝ) (hq : ∀ z, Q z z ≤ 0) :
    (∑ i, ∑ j, A i j * Q (e i) (e j)) ≤ 0 := by
  have ha : 0 < A 0 0 := by
    have h := he !₂[1, 0]
    simp [Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq] at h
    exact hν.trans_le h
  have hd : 0 ≤ A 0 0 * A 1 1 - A 0 1 ^ 2 := by
    apply nonneg_of_mul_nonneg_right _ ha
    have hh := he !₂[-A 0 1, A 0 0]
    refine (mul_nonneg hν.le (sq_nonneg _)).trans (hh.trans ?_)
    simp [Fin.sum_univ_two, hs]
    exact le_of_eq (by ring)
  apply nonpos_of_mul_nonpos_right _ ha
  refine le_trans (le_of_eq ?_) (add_nonpos (hq (A 0 0 • e 0 + A 0 1 • e 1))
    (mul_nonpos_of_nonneg_of_nonpos hd (hq (e 1))))
  simp only [Fin.sum_univ_two, hs, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

theorem dt_contact {ν : ℝ} {A : Mat} {f v : E → ℝ} {y : E} (hν : 0 < ν)
    (hs : A 1 0 = A 0 1)
    (he : ∀ z : E, ν * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, A i j * z i * z j)
    (hf : ContDiffAt ℝ 2 f y) (hv : ContDiffAt ℝ 2 v y)
    (hmax : IsLocalMax (fun w => f w - v w) y) :
    D v y = D f y ∧
    (∑ i, ∑ j, A i j * D (D f) y (e i) (e j)) ≤ ∑ i, ∑ j, A i j * D (D v) y (e i) (e j) := by
  let g := fun w => f w - v w
  have hd : D g =ᶠ[𝓝 y] D f - D v := by
    filter_upwards [hf.eventually (by simp), hv.eventually (by simp)] with z hz hz'
    exact ((hz.differentiableAt (by decide)).hasFDerivAt.fun_sub
      (hz'.differentiableAt (by decide)).hasFDerivAt).fderiv
  have h₀ : D g y = 0 := hmax.fderiv_eq_zero
  have h₂ : D (D g) y = D (D f) y - D (D v) y := by
    rw [hd.fderiv_eq]
    exact (((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.sub
      ((hv.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  refine ⟨(sub_eq_zero.mp (hd.self_of_nhds.symm.trans h₀)).symm, sub_nonpos.mp ?_⟩
  have hg : ContDiffAt ℝ 2 g (y + 0) := by simpa using hf.sub hv
  have hm : IsLocalMax g (y + 0) := by simpa using hmax
  have hc : ContDiffAt ℝ 2 (fun z : E => y + z) 0 := contDiffAt_const.add contDiffAt_id
  have hq (z : E) : D (D g) y z z ≤ 0 := by
    have h := RemovalCriteria.hessian_nonpos_of_localMax (hg.comp 0 hc)
      (hm.comp_continuous hc.continuousAt) z
    change D (D (fun z => g (y + z))) 0 z z ≤ 0 at h
    simp only [show D (fun z => g (y + z)) = fun z => D g (y + z) from
      funext fun _ => fderiv_comp_add_left _, fderiv_comp_add_left, add_zero] at h
    exact h
  have hh := dt_negative_form hν hs he _ hq
  rw [h₂] at hh
  simpa only [sub_apply, mul_sub, Finset.sum_sub_distrib] using hh

end RemovableSingularityLean.LocalGeometry
