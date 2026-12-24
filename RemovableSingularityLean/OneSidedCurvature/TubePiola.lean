/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOWeakTest
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Signed planar Piola identity for smooth maps

§4. Differentiate the two rows of the adjugate applied to the
composed vector field. Symmetry of the second derivative cancels the
mixed terms. The remaining terms contain the signed determinant, so
the identity also holds at critical points.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open MeasureTheory Metric Set LocalGeometry
open scoped ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "K" => closedBall (0 : Plane)
local notation "B" => ball (0 : Plane)

/-- Entry of the planar differential in the Euclidean basis. -/
@[expose] noncomputable def tubeMinor (P : Plane → Plane) (x : Plane) (i j : Fin 2) : ℝ :=
  D P x (e j) i

/-- Signed planar Jacobian. -/
@[expose] noncomputable def tubeDet (P : Plane → Plane) (x : Plane) : ℝ :=
  tubeMinor P x 0 0 * tubeMinor P x 1 1 - tubeMinor P x 0 1 * tubeMinor P x 1 0

/-- The adjugate applied to target coordinates. -/
@[expose] noncomputable def tubeAdj (P : Plane → Plane) (x : Plane)
    (z : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then tubeMinor P x 1 1 * z 0 - tubeMinor P x 0 1 * z 1
  else tubeMinor P x 0 0 * z 1 - tubeMinor P x 1 0 * z 0

variable {P : Plane → Plane} {z : Fin 2 → Plane → ℝ} {x : Plane} {r : ℝ}

private theorem tube_minor_continuous (hP : ∀ x ∈ K r, ContDiffAt ℝ 1 P x) (i j : Fin 2) :
    ContinuousOn (fun x => tubeMinor P x i j) (K r) := by
  intro x hx
  have hd := ((hP x hx).fderiv_right (m := 0) (by decide)).continuousAt
  exact ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.continuousAt.comp
    (hd.clm_apply continuousAt_const)).continuousWithinAt

theorem tube_det_continuous (hP : ∀ x ∈ K r, ContDiffAt ℝ 1 P x) :
    ContinuousOn (tubeDet P) (K r) := by
  have h := tube_minor_continuous hP
  exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

theorem tube_adj_continuous (hP : ∀ x ∈ K r, ContDiffAt ℝ 1 P x)
    (hz : ∀ j, ContinuousOn (z j) (K r)) (i : Fin 2) :
    ContinuousOn (fun x => tubeAdj P x (fun j => z j x) i) (K r) := by
  have h := tube_minor_continuous hP
  by_cases hi : i = 0
  · simp only [tubeAdj,ite_eq_left hi]
    exact ((h 1 1).mul (hz 0)).sub ((h 0 1).mul (hz 1))
  simp only [tubeAdj,ite_eq_right hi]
  exact ((h 0 0).mul (hz 1)).sub ((h 1 0).mul (hz 0))

private theorem tube_minor_c1 (hP : ContDiffAt ℝ 2 P x) (i j : Fin 2) :
    ContDiffAt ℝ 1 (fun y => tubeMinor P y i j) x :=
  (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.contDiffAt.comp x
    ((hP.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const)

private theorem tube_adj_c1 (hP : ContDiffAt ℝ 2 P x)
    (hz : ∀ i, ContDiffAt ℝ 1 (z i) (P x)) (i : Fin 2) :
    ContDiffAt ℝ 1 (fun y => tubeAdj P y (fun j => z j (P y)) i) x := by
  have h := tube_minor_c1 hP
  have hZ (j) := (hz j).comp x (hP.of_le (by decide))
  by_cases hi : i = 0
  · simp only [tubeAdj,ite_eq_left hi]
    exact ((h 1 1).mul (hZ 0)).sub ((h 0 1).mul (hZ 1))
  simp only [tubeAdj,ite_eq_right hi]
  exact ((h 0 0).mul (hZ 1)).sub ((h 1 0).mul (hZ 0))

private theorem tube_minor_mixed (hP : ContDiffAt ℝ 2 P x) (i j k : Fin 2) :
    D (fun y => tubeMinor P y i j) x (e k) = D (fun y => tubeMinor P y i k) x (e j) := by
  have h (s t : Fin 2) : D (fun y => tubeMinor P y i s) x (e t) =
      D (D P) x (e t) (e s) i := by
    have hc := (hP.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    have hd := hc.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (e s) x)
    have h' := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp x hd
    simpa [tubeMinor,Function.comp_def] using DFunLike.congr_fun h'.fderiv (e t)
  rw [h,h,hP.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) (e k) (e j)]

private theorem tube_piola_div (hP : ContDiffAt ℝ 2 P x)
    (hz : ∀ i, ContDiffAt ℝ 1 (z i) (P x)) :
    (∑ i, D (fun y => tubeAdj P y (fun j => z j (P y)) i) x (e i)) =
      tubeDet P x * ∑ i, D (z i) (P x) (e i) := by
  let m := fun i j y => tubeMinor P y i j
  let Z := fun i y => z i (P y)
  have hm (i j) : DifferentiableAt ℝ (m i j) x :=
    (tube_minor_c1 hP i j).differentiableAt one_ne_zero
  have hZ (i) : DifferentiableAt ℝ (Z i) x :=
    ((hz i).differentiableAt one_ne_zero).comp x (hP.differentiableAt (by decide))
  have hD (i j) : D (Z i) x (e j) = ∑ k, m k j x * D (z i) (P x) (e k) := by
    have h := fderiv_comp x ((hz i).differentiableAt one_ne_zero)
      (hP.differentiableAt (by decide))
    change D (z i ∘ P) x (e j) = _
    rw [h,ContinuousLinearMap.comp_apply,← (e).sum_repr (D P x (e j)),map_sum]
    simp only [map_smul,smul_eq_mul,EuclideanSpace.basisFun_repr,m,tubeMinor]
  have hmix (i) : D (m i 1) x (e 0) = D (m i 0) x (e 1) := tube_minor_mixed hP i 1 0
  have hmul (i j k) := (hm i j).hasFDerivAt.mul (hZ k).hasFDerivAt
  rw [Fin.sum_univ_two]
  change D (m 1 1 * Z 0 - m 0 1 * Z 1) x (e 0) +
    D (m 0 0 * Z 1 - m 1 0 * Z 0) x (e 1) = _
  rw [((hmul 1 1 0).sub (hmul 0 1 1)).fderiv,((hmul 0 0 1).sub (hmul 1 0 0)).fderiv]
  simp only [sub_apply,add_apply,smul_apply,smul_eq_mul,hmix,hD,Fin.sum_univ_two]
  unfold tubeDet m
  ring

private theorem tube_piola_ibp {u : Plane → ℝ} {A : Fin 2 → Plane → ℝ}
    (hA : ∀ i, ∀ x ∈ K r, ContDiffAt ℝ 1 (A i) x)
    (hu : ContDiff ℝ 1 u) (hk : HasCompactSupport u) (ht : tsupport u ⊆ B r) :
    (∫ x in B r, ∑ i, D u x (e i) * A i x) = -(∫ x in B r, u x * ∑ i, D (A i) x (e i)) := by
  have hc := isCompact_closedBall (0 : Plane) r
  have hL (i) : IntegrableOn (fun x => D u x (e i) * A i x) (B r) := by
    have hd : ContinuousOn (fun x => D u x (e i)) (K r) :=
      ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
    have ha : ContinuousOn (A i) (K r) := fun x hx => (hA i x hx).continuousAt.continuousWithinAt
    exact ((hd.mul ha).integrableOn_compact hc).mono_set ball_subset_closedBall
  have hR (i) : IntegrableOn (fun x => u x * D (A i) x (e i)) (B r) := by
    have hd : ContinuousOn (fun x => D (A i) x (e i)) (K r) := fun x hx =>
      (((hA i x hx).fderiv_right (m := 0) (by decide)).continuousAt.clm_apply
        continuousAt_const).continuousWithinAt
    exact ((hu.continuous.continuousOn.mul hd).integrableOn_compact hc).mono_set
      ball_subset_closedBall
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hL i),integral_finsetSum _ (fun i _ => hR i),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← neg_eq_iff_eq_neg]
  simpa only [smul_eq_mul] using
    (jo_disk_ibp (fun x hx => hA i x (ball_subset_closedBall hx)) (e i) hu hk ht).symm

/-- Weak signed Piola identity on the disk, with no restriction on the
sign or rank of the differential of the map. -/
theorem tube_piola_smooth {P : Plane → Plane} {z : Fin 2 → Plane → ℝ}
    {u : Plane → ℝ} {r : ℝ} (hP : ∀ x ∈ K r, ContDiffAt ℝ 2 P x)
    (hz : ∀ i, ∀ x ∈ K r, ContDiffAt ℝ 1 (z i) (P x))
    (hu : ContDiff ℝ 1 u) (hk : HasCompactSupport u) (ht : tsupport u ⊆ B r) :
    (∫ x in B r, ∑ i, D u x (e i) * tubeAdj P x (fun j => z j (P x)) i) =
      -(∫ x in B r, u x * tubeDet P x * ∑ i, D (z i) (P x) (e i)) := by
  let A := fun i x => tubeAdj P x (fun j => z j (P x)) i
  have ha (i) (x) (hx : x ∈ K r) : ContDiffAt ℝ 1 (A i) x :=
    tube_adj_c1 (hP x hx) (fun j => hz j x hx) i
  refine (tube_piola_ibp ha hu hk ht).trans (congrArg Neg.neg ?_)
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  have h := ball_subset_closedBall hx
  unfold A
  rw [tube_piola_div (hP x h) (fun i => hz i x h),mul_assoc]

end RemovableSingularityLean.OneSidedCurvature
