/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhitePlanar
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Uniform coefficients for the interior graph estimate

§2 and §3. The vertical Hessian and mixed trace of the
integrand are C¹ on the compact range used by all the rescalings.
Only derivatives up to order three enter this estimate.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set InnerProductSpace LocalGeometry
open scoped RealInnerProductSpace

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
variable {F : E3 → E3 → ℝ} {x n : E3}
local notation "P" => (fun z : E3 × E3 => fderiv ℝ (fderiv ℝ (F (Prod.fst z))) (Prod.snd z))
local notation "H" => (fun z : E3 × E3 => mixedNormalTrace F (Prod.fst z) (Prod.snd z))
local notation "W" => (Set.prod (closedBall (0 : E3) (1 / 2))
  (closedBall (0 : E3) 3 ⊓ Set.ofPred (fun v : E3 => 1 ≤ ‖v‖)))

theorem white_coefficients_smooth
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n)) :
    ContDiffAt ℝ 1 (fun z => (P z, H z)) (x, n) := by
  let V := fun y => fderiv ℝ (F y)
  have h : ContDiffAt ℝ 3 (Function.uncurry fun p : E3 × E3 => F p.1) ((x, n), n) :=
    hg.comp (f := fun p : (E3 × E3) × E3 => (p.1.1, p.2)) ((x, n), n)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hd : ContDiffAt ℝ 2 (Function.uncurry V) (x, n) :=
    h.fderiv contDiffAt_snd (by norm_num)
  have hp : ContDiffAt ℝ 2 (Function.uncurry fun p : E3 × E3 => V p.1) ((x, n), n) :=
    hd.comp (f := fun p : (E3 × E3) × E3 => (p.1.1, p.2)) ((x, n), n)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hn : ContDiffAt ℝ 2 (Function.uncurry fun y => gradient (F y)) (x, n) :=
    (toDual ℝ E3).symm.contDiff.contDiffAt.comp _ hd
  have hn' : ContDiffAt ℝ 2 (Function.uncurry fun p : E3 × E3 =>
      fun y => gradient (F y) p.2) ((x, n), x) :=
    hn.comp (f := fun p : (E3 × E3) × E3 => (p.2, p.1.2)) ((x, n), x)
      (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  have hm : ContDiffAt ℝ 1
      (fun p : E3 × E3 => fderiv ℝ (fun y => gradient (F y) p.2) p.1) (x, n) :=
    hn'.fderiv contDiffAt_fst (by norm_num)
  have hi (j : Fin 3) : ContDiffAt ℝ 1 (fun p : E3 × E3 =>
      ⟪b₃ j, fderiv ℝ (fun y => gradient (F y) p.2) p.1 (b₃ j)⟫) (x, n) :=
    contDiffAt_const.inner ℝ (hm.clm_apply contDiffAt_const)
  have hH : ContDiffAt ℝ 1 H (x, n) := by
    simp only [mixedNormalTrace, Fin.sum_univ_three]
    exact ((hi 0).add (hi 1)).add (hi 2)
  exact (hp.fderiv contDiffAt_snd (by norm_num)).prodMk hH

/-- A common Lipschitz and size bound, chosen before the translation,
scale and graph frame. The area vector has length between one and three. -/
theorem white_coefficient_bounds (hg : ∀ y ∈ ball (0 : E3) 1, ∀ z, z ≠ 0 →
    ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) :
    ∃ K : ℝ, 1 ≤ K ∧ (∀ z ∈ W, ‖P z‖ ≤ K ∧ |H z| ≤ K) ∧
      ∀ z ∈ W, ∀ w ∈ W, ‖P z - P w‖ ≤ K * dist z w ∧ |H z - H w| ≤ K * dist z w := by
  have hw : IsCompact W := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))
  let C := fun z => (P z, H z)
  have hl : LocallyLipschitzOn W C := by
    rintro ⟨y, v⟩ ⟨hy, _, hv⟩
    have hv' : v ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos hv)
    obtain ⟨L, t, ht, hL⟩ := (white_coefficients_smooth
      (hg _ (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hy) v hv')).exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (f := C) hw hl
  obtain ⟨M, hM⟩ := hw.exists_bound_of_continuousOn (f := C) hl.continuousOn
  let K := max 1 (max M (L : ℝ))
  refine ⟨K, le_max_left _ _, ?_, ?_⟩
  · intro z hz
    have h := (hM z hz).trans (show M ≤ K from (le_max_left _ _).trans (le_max_right _ _))
    simpa only [C, Prod.norm_def, Real.norm_eq_abs, max_le_iff] using h
  · intro z hz w hw'
    have h := (hL.dist_le_mul z hz w hw').trans (mul_le_mul_of_nonneg_right
      (show (L : ℝ) ≤ K from (le_max_right _ _).trans (le_max_right _ _)) dist_nonneg)
    have hh : ‖C z - C w‖ ≤ K * dist z w := (dist_eq_norm (C z) (C w)) ▸ h
    simpa only [C, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff] using hh

end RemovableSingularityLean.RemovalCriteria
