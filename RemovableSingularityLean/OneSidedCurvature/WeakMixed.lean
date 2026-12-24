/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOWeakNormal
import RemovableSingularityLean.LocalGeometry.GBEnergy
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.NormNum

/-!
# Symmetry of the weak second derivatives of the normal

§4. Transfer both derivatives to a smooth test function, whose
classical Hessian is symmetric. The weak derivative representatives
from the graph estimate then agree almost everywhere. This is the
mixed derivative step for Codazzi in the weighted curvature estimate.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric MeasureTheory Set LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "B" => ball (0 : Plane)
local notation "μ" => fun t : ℝ => volume.restrict (B t)

variable {p : ℝ≥0∞} {r R : ℝ} {ν : Plane → Space} {h : Fin 2 → Fin 2 → Plane → Space}

private theorem weak_mixed_symmetry_of_tests (hp : 1 ≤ p)
    (hLp : ∀ i j, MemLp (h i j) p (μ r))
    (hfirst : ∀ i, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B r →
      (∫ x in B r, ψ x • D ν x (e i)) = -(∫ x in B r, D ψ x (e i) • ν x))
    (hweak : ∀ i j, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B r →
      (∫ x in B r, ψ x • h i j x) = -(∫ x in B r, D ψ x (e j) • D ν x (e i))) :
    ∀ᵐ x ∂(μ r), ∀ i j, h i j x = h j i x := by
  have : IsFiniteMeasure (μ r) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  have hi : IntegrableOn (fun x => h i j x - h j i x) (B r) :=
    ((hLp i j).sub (hLp j i)).integrable hp
  rw [ae_restrict_iff' measurableSet_ball]
  refine (isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    hi.locallyIntegrableOn ?_).mono fun _ hx hx' => sub_eq_zero.mp (hx hx')
  intro ψ hψ hs ht
  have hc : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  have he (k l : Fin 2) : (∫ x in B r, ψ x • h k l x) =
      ∫ x in B r, D (D ψ) x (e k) (e l) • ν x := by
    have hd : ContDiff ℝ 1 (fun y => D ψ y (e l)) :=
      contDiff_iff_contDiffAt.mpr fun _ => (graphbound_gradient_at hc.contDiffAt (e l)).1
    rw [hweak k l ψ (hc.of_le (by decide)) hs ht,
      hfirst k _ hd (hs.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans ht), neg_neg]
    refine setIntegral_congr_fun measurableSet_ball fun y _ => ?_
    rw [(graphbound_gradient_at (hc.contDiffAt (x := y)) (e l)).2]
  have hz (x) (hx : x ∉ B r) : ψ x • (h i j x - h j i x) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (mt (@ht x) hx), zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  simp only [smul_sub]
  have hint (k l) := jo_disk_integrable hp (hLp k l) hψ.continuous.continuousOn
  rw [integral_sub (hint i j) (hint j i), sub_eq_zero, he, he]
  refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
  rw [(hc.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num) (e i) (e j)]

/-- A C¹ ambient field on a planar disk with weak second partials in Lᵖ
has a symmetric weak Hessian on one common set of full measure. -/
theorem weak_mixed_symmetry (hr : r < R) (hp : 1 ≤ p)
    (hν : ∀ x ∈ B R, ContDiffAt ℝ 1 ν x) (hLp : ∀ i j, MemLp (h i j) p (μ r))
    (hweak : ∀ i j, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B r →
      (∫ x in B r, ψ x • h i j x) = -(∫ x in B r, D ψ x (e j) • D ν x (e i))) :
    ∀ᵐ x ∂(μ r), ∀ i j, h i j x = h j i x :=
  weak_mixed_symmetry_of_tests hp hLp
    (fun i _ => jo_disk_ibp (fun x hx => hν x (ball_subset_ball hr.le hx)) (e i)) hweak

/-- Symmetry for the explicit weak second partials of the upward normal
in the graph estimate. Only the graph's first two classical derivatives
and its weak third derivatives enter the formula. -/
theorem graph_weak_normal_symmetry (hr : r < R) (hp : 1 ≤ p) {u : Plane → ℝ}
    (hu : ∀ x ∈ B R, ContDiffAt ℝ 2 u x)
    {g : Fin 2 → Fin 2 → Fin 2 → Plane → ℝ} (hg : ∀ i j k, MemLp (g i j k) p (μ r))
    (hw : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B r →
      ∀ i j k, (∫ x in B r, g i j k x * φ x) =
        -(∫ x in B r, D (D u) x (e i) (e j) * D φ x (e k)))
    {I : Plane →ₗᵢ[ℝ] Space} {n : Space} (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n, I w⟫ = 0) :
    let F := fun w => ‖n - I w‖⁻¹ • (n - I w)
    let L := fun j x => D F (gradient u x) (e j)
    let T := fun i k x =>
      ∑ j, (g i j k x • L j x + D (D u) x (e i) (e j) • D (L j) x (e k))
    ∀ᵐ x ∂(μ r), ∀ i k, T i k x = T k i x := by
  intro F L T
  have hN := (jo_weak_normal hr hp hu hg hw hn hi).2.2
  exact weak_mixed_symmetry_of_tests (ν := fun x => F (gradient u x)) (h := T) hp
    (fun i k => (hN i k).2.1)
    (fun i φ hφ hs ht => ((hN i i).2.2 φ hφ hs ht).1)
    (fun i k φ hφ hs ht => ((hN i k).2.2 φ hφ hs ht).2)

end RemovableSingularityLean.OneSidedCurvature
