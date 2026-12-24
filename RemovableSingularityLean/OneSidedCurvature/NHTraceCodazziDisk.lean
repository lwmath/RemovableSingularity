/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHWeakRuleBase
public import RemovableSingularityLean.OneSidedCurvature.HigherWeakCodazzi
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.Ring

/-!
# Weak differentiation of the identities in the normal height comparison

§2. The second derivatives of the graph and first derivatives
of its height occur linearly. On one set of full measure the two partial
identities can be evaluated on any vector in the parameter plane.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Metric MeasureTheory
open scoped ENNReal ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {r : ℝ} {p : ℝ≥0∞}
local notation "U" => ball (0 : Plane) r
local notation "K" => closedBall (0 : Plane) r
local notation "μ" => volume.restrict U

theorem nh_disk_zero {u g : Plane → ℝ} {v : Plane} (hp : 1 ≤ p)
    (hw : nhWeakDisk r p v u g) (hu : ∀ x ∈ U, u x = 0) : ∀ᵐ x ∂μ, g x = 0 := by
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hi : IntegrableOn g U := hw.2.1.integrable hp
  rw [ae_restrict_iff' measurableSet_ball]
  apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn
  intro φ hφ hs ht
  have hz (x) (hx : x ∉ U) : φ x • g x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (mt (@ht x) hx), zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  simp only [smul_eq_mul,hw.2.2 _ (hφ.of_le (by simp)) hs ht,neg_eq_zero]
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hu x hx,mul_zero]

private theorem nh_disk_sum {ι : Type} [Fintype ι] {u g : ι → Plane → ℝ} {v : Plane}
    (hp : 1 ≤ p) (hw : ∀ i, nhWeakDisk r p v (u i) (g i)) :
    nhWeakDisk r p v (fun x => ∑ i, u i x) (fun x => ∑ i, g i x) := by
  classical
  suffices ∀ s : Finset ι, nhWeakDisk r p v (fun x => ∑ i ∈ s, u i x)
      (fun x => ∑ i ∈ s, g i x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [nhWeakDisk,continuousOn_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact nh_weak_disk_add hp (hw i) ih

/-- Differentiate a vanishing affine combination with C¹ coefficients.
The exceptional set is independent of the direction v. -/
theorem nh_trace_product {ι : Type} [Fintype ι] {u a : ι → Plane → ℝ}
    {du : ι → Fin 2 → Plane → ℝ} {b : Plane → ℝ}
    (hp : 1 ≤ p) (hw : ∀ i k, nhWeakDisk r p (e k) (u i) (du i k))
    (ha : ∀ i, ∀ x ∈ K, ContDiffAt ℝ 1 (a i) x) (hb : ∀ x ∈ K, ContDiffAt ℝ 1 b x)
    (hz : ∀ x ∈ U, b x + ∑ i, a i x * u i x = 0) :
    ∀ᵐ x ∂μ, ∀ v : Plane, D b x v +
      ∑ i, (a i x * (∑ k, (e).repr v k * du i k x) + D (a i) x v * u i x) = 0 := by
  have h (k : Fin 2) := nh_disk_zero hp
    (nh_weak_disk_add hp (nh_weak_disk_classical (e k) p hb)
      (nh_disk_sum hp (fun i => nh_weak_disk_mul hp (hw i k) (ha i)))) hz
  filter_upwards [ae_all_iff.mpr h] with x hx
  intro v
  have hsum : ∑ k, (e).repr v k * (D b x (e k) +
      ∑ i, (a i x * du i k x + D (a i) x (e k) * u i x)) = 0 :=
    Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (hx k)
  have he (f : Plane →L[ℝ] ℝ) : ∑ k, (e).repr v k * f (e k) = f v := by
    simp_rw [← smul_eq_mul,← map_smul,← map_sum,(e).sum_repr]
  simp only [show ∀ k, (e).repr v k * (D b x (e k) +
      ∑ i, (a i x * du i k x + D (a i) x (e k) * u i x)) =
      (e).repr v k * D b x (e k) + ∑ i, (e).repr v k *
        (a i x * du i k x + D (a i) x (e k) * u i x) from fun k => by
          rw [mul_add,Finset.mul_sum]] at hsum
  rw [Finset.sum_add_distrib,he,Finset.sum_comm] at hsum
  refine Eq.trans ?_ hsum
  refine congrArg (D b x v + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [← he (D (a i) x),Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

end RemovableSingularityLean.OneSidedCurvature

/-!
## Covariant shape columns from the weak partials of the normal

§2. The chart Codazzi identity exchanges the first two
slots. Weak differentiation of the symmetry of the shape exchanges
the last two. The resulting cyclic symmetry holds for the actual
vector columns in the frame used by the Jacobi operator.
-/

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open RemovableSingularityLean.OneSidedCurvature
open Set Metric MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Frame" => Fin 2 → E3
local notation "D" => fderiv ℝ
variable {r R : ℝ} {p : ℝ≥0∞}
local notation "U" => ball (0 : Plane) r
local notation "K" => closedBall (0 : Plane) r
local notation "μ" => volume.restrict U

variable {N X : Plane → E3} {E : Fin 2 → Plane → E3} {Q : E3 →L[ℝ] Plane}

/-- Ambient vector with components the entries of the covariant
derivative of A in direction i. -/
@[expose] noncomputable def nhShapeColumn (Q : E3 →L[ℝ] Plane) (E : Fin 2 → Plane → E3)
    (x : Plane) (A : Mat) (dA : Fin 2 → Mat) (i j : Fin 2) : E3 :=
  ∑ l, higherCovariant A dA E x (Q (E i x)) j l • E l x

private theorem nh_column_paired {x : Plane} (A : Mat) (dA : Fin 2 → Mat)
    (he : Orthonormal ℝ (fun i => E i x)) (i j l : Fin 2) :
    ⟪nhShapeColumn Q E x A dA i j,E l x⟫ =
      higherCovariant A dA E x (Q (E i x)) j l := by
  simp only [nhShapeColumn,sum_inner,real_inner_smul_left,orthonormal_iff_ite.mp he,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

private theorem nh_covariant_symmetric {x : Plane} {A : Mat} {dA : Fin 2 → Mat}
    (hs : ∀ i j, A i j = A j i) (hd : ∀ k i j, dA k i j = dA k j i)
    (E : Fin 2 → Plane → E3) (v : Plane) (i j : Fin 2) :
    higherCovariant A dA E x v i j = higherCovariant A dA E x v j i := by
  simp only [higherCovariant,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.mul_apply,Matrix.transpose_apply]
  have h₁ (k) := hd k i j
  have h₂ (l) := hs i l
  have h₃ (l) := hs j l
  simp only [h₁,h₂,h₃,mul_comm (A _ _)]
  ring

/-- Weak derivatives of the entries and the corresponding vector
Codazzi identity. No classical third derivative is required. -/
theorem nh_trace_columns {h : Fin 2 → Fin 2 → Plane → E3}
    (hr : r < R) (hp : 1 ≤ p)
    (hX : ∀ x ∈ ball 0 R, ContDiffAt ℝ 2 X x) (hN : ∀ x ∈ ball 0 R, ContDiffAt ℝ 1 N x)
    (hn : ∀ x ∈ ball 0 R, ‖N x‖ = 1) (ht : ∀ x ∈ ball 0 R, ∀ v, ⟪N x,D X x v⟫ = 0)
    (hLp : ∀ i j, MemLp (h i j) p μ)
    (hw : ∀ i j, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∫ x in U, ψ x • h i j x) = -(∫ x in U, D ψ x (b j) • D N x (b i)))
    (Q : E3 →L[ℝ] Plane) (hq : ∀ x ∈ ball 0 R, ∀ v, Q (D X x v) = v)
    (hE : ∀ i, ∀ x ∈ ball 0 R, ContDiffAt ℝ 1 (E i) x)
    (he : ∀ x ∈ ball 0 R, Orthonormal ℝ (fun i => E i x))
    (hT : ∀ x ∈ ball 0 R, ∀ i, ⟪N x,E i x⟫ = 0) :
    let A := higherChartShape Q N E
    ∃ dA : Plane → Fin 2 → Mat,
      (∀ i j k, nhWeakDisk r p (b k) (fun x => A x i j) (fun x => dA x k i j)) ∧
      ∀ᵐ x ∂μ,
        let C := nhShapeColumn Q E x (A x) (dA x)
        (∀ i j, ⟪N x,C i j⟫ = 0) ∧ (∀ i j l, ⟪C i j,E l x⟫ = ⟪C l i,E j x⟫) := by
  intro A
  obtain ⟨dA,hweak,hcy⟩ := higher_weak_codazzi hr hp hX hN hn ht hLp hw Q hq hE he hT
  have hsymm (x) (hx : x ∈ U) (i j) : A x i j = A x j i := by
    have hu := ball_subset_ball hr.le hx
    have hi : Function.Injective (D X x) := Function.LeftInverse.injective (hq x hu)
    have hq' (k) : D X x (Q (E k x)) = E k x := by
      obtain ⟨v,hv⟩ := (jo_patch_range (hn x hu) hi (ht x hu) _).mp (hT x hu k)
      rw [← hv,hq x hu]
    have hs := jo_patch_symm (hX x hu) ((hN x hu).differentiableAt one_ne_zero)
      (eventually_of_mem (isOpen_ball.mem_nhds hu) ht) (Q (E i x)) (Q (E j x))
    rw [hq',hq'] at hs
    exact hs
  have hentries (i j k : Fin 2) :
      nhWeakDisk r p (b k) (fun x => A x i j) (fun x => dA x k i j) := by
    refine ⟨?_,(hweak k i j).1,?_⟩
    · intro x hx
      have hu := closedBall_subset_ball hr hx
      exact ((((hN x hu).fderiv_right (m := 0) (by decide)).continuousAt.clm_apply
        (Q.continuous.continuousAt.comp (hE i x hu).continuousAt)).inner
          (hE j x hu).continuousAt).continuousWithinAt
    · intro φ hφ hs ht'
      simpa only [mul_comm] using (hweak k i j).2 φ hφ hs ht'
  have hds : ∀ᵐ x ∂μ, ∀ k i j, dA x k i j = dA x k j i := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    exact (nh_disk_zero hp (nh_weak_disk_sub hp (hentries i j k) (hentries j i k))
      (fun x hx => sub_eq_zero.mpr (hsymm x hx i j))).mono fun _ h' => sub_eq_zero.mp h'
  refine ⟨dA,hentries,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball,hcy,hds] with x hx hcx hs
  have hu := ball_subset_ball hr.le hx
  constructor
  · intro i j
    simp only [nhShapeColumn,inner_sum,real_inner_smul_right,hT x hu,mul_zero,Finset.sum_const_zero]
  intro i j l
  rw [nh_column_paired _ _ (he x hu),nh_column_paired _ _ (he x hu),
    nh_covariant_symmetric (hsymm x hx) hs]
  exact hcx i l j

end RemovableSingularityLean.OneSidedCurvature
