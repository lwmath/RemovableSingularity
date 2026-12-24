/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandHeightFlux
public import RemovableSingularityLean.Weights.BandHeightLip
import Mathlib.Tactic.Ring

/-!
# Physical Hessian columns and the product rule

The inverse scale acts on the direction of differentiation. The
first derivative of the rescaled height is unchanged.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {E : Fin 2 → Plane → E3}
  {Q : E3 →L[ℝ] Plane} {x : Plane}

variable {r : ℝ} {q : ℝ≥0∞}
local notation "K" => closedBall (0:Plane) r
local notation "U" => ball (0:Plane) r
local notation "μ" => volume.restrict (ball (0:Plane) r)

theorem band_height_subdisk {H : Plane → ℝ} {W : Fin 2 → Fin 2 → Plane → ℝ}
    (hr : r < 1/2) (hH : ∀ x ∈ ball (0:Plane) (1/2), ContDiffAt ℝ 1 H x)
    (hw : ∀ k j,
      let D₀ := ball (0:Plane) (1/2)
      MemLp (W k j) q (volume.restrict D₀) ∧
      ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ D₀ →
        (∫ x in D₀, ψ x * W k j x) = -(∫ x in D₀, D ψ x (b j) * D H x (b k)))
    (k j : Fin 2) : nhWeakDisk r q (b j) (fun x => D H x (b k)) (W k j) := by
  let D₀ := ball (0:Plane) (1/2)
  have hsub : K ⊆ D₀ := closedBall_subset_ball hr
  have hsm : U ⊆ D₀ := ball_subset_closedBall.trans hsub
  refine ⟨?_,(hw k j).1.mono_measure (Measure.restrict_mono hsm le_rfl),?_⟩
  · intro x hx
    have hc := (hH x (hsub hx)).fderiv_right (m := 0) (by decide)
    exact (hc.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  · intro ψ hψ hs ht
    have he (V : Set Plane) (hv : tsupport ψ ⊆ V) :
        (∫ x in V, ψ x * W k j x) = (∫ x, ψ x * W k j x) ∧
        (∫ x in V, D ψ x (b j) * D H x (b k)) = (∫ x, D ψ x (b j) * D H x (b k)) := by
      constructor
      · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (mt (@hv x) hx), zero_mul]
      · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          simp [fderiv_of_notMem_tsupport ℝ (mt (@hv x) hx)]
    rw [(he _ ht).1, (he _ ht).2, ← (he _ (ht.trans hsm)).1, ← (he _ (ht.trans hsm)).2]
    exact (hw k j).2 _ hψ hs (ht.trans hsm)

theorem band_height_column_scale (Q : E3 →L[ℝ] Plane) (E : Fin 2 → Plane → E3)
    (x : Plane) (p : Fin 2 → ℝ) (dp : Fin 2 → Fin 2 → ℝ) (s : ℝ) (i : Fin 2) :
    nhHessianColumn (s • Q) E x p dp i = s • nhHessianColumn Q E x p dp i := by
  simp only [nhHessianColumn, higherConnection, smul_apply, Matrix.of_apply,
    OrthonormalBasis.repr_apply_apply, real_inner_smul_right]
  simp only [map_smul,real_inner_smul_left,
    mul_assoc, ← Finset.mul_sum, ← mul_sub, mul_smul, Finset.smul_sum]

theorem band_height_column_mul (Q : E3 →L[ℝ] Plane) (E : Fin 2 → Plane → E3)
    (x : Plane) (p : Fin 2 → ℝ) (dp : Fin 2 → Fin 2 → ℝ)
    (a : ℝ) (L : Plane →L[ℝ] ℝ) (i : Fin 2) :
    nhHessianColumn Q E x (fun j => a * p j) (fun k j => a * dp k j + L (b k) * p j) i =
      a • nhHessianColumn Q E x p dp i + L (Q (E i x)) • (∑ j, p j • E j x) := by
  let v := Q (E i x)
  have hl : L v = ∑ k, (b).repr v k * L (b k) := by
    simp_rw [← smul_eq_mul, ← map_smul, ← map_sum, (b).sum_repr]
  unfold nhHessianColumn
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← mul_smul, ← add_smul]
  congr 1
  simp only [show Q (E i x) = v from rfl,hl,Fin.sum_univ_two]
  ring

end RemovableSingularityLean.Weights

/-!
## Weak divergence of a weighted physical height

§6. The Hessian and the weak equation use
the same entries W and the same projection Q.
-/

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {E : Fin 2 → Plane → E3}
  {Q : E3 →L[ℝ] Plane} {x : Plane}

variable {r : ℝ} {q : ℝ≥0∞}
local notation "K" => closedBall (0:Plane) r
local notation "U" => ball (0:Plane) r
local notation "μ" => volume.restrict (ball (0:Plane) r)

theorem band_height_weighted_disk {s : ℝ} (hc : ∀ x ∈ K, ContDiffAt ℝ 2 X x)
    (hi : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, Function.Injective (D X y))
    (hN : ∀ x ∈ K, ContDiffAt ℝ 1 N x) (hn : ∀ x ∈ K, ‖N x‖ = 1)
    (ht : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∀ i, ⟪N y,D X y (b i)⟫ = 0)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    (hh : ∀ x ∈ K, ∀ (z : E3) (t : ℝ), F (X x) (t • z) = |t| * F (X x) z)
    (hq : ∀ x ∈ K, ∀ v, (s⁻¹ • Q) (D X x v) = v)
    (hE : ∀ j, ∀ x ∈ K, ContDiffAt ℝ 1 (E j) x)
    (he : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, Orthonormal ℝ (fun i => E i y))
    (hT : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∀ i, ⟪N y,E i y⟫ = 0)
    {H a : Plane → ℝ} {W : Fin 2 → Fin 2 → Plane → ℝ}
    (hp : 1 ≤ q) (hw : ∀ k j, nhWeakDisk r q (b j) (fun x => D H x (b k)) (W k j))
    (ha : ∃ C, LipschitzOnWith C a K) (hd : ∀ᵐ x ∂μ, DifferentiableAt ℝ a x) :
    let g := nhChartGradient Q E H
    let B := fun x => s⁻¹ • nhHessianColumn Q E x (fun j => ⟪g x,E j x⟫)
      (nhSlopePartial Q E H W x)
    let A := fun x => s⁻¹ • (fun j => D N x (Q (E j x)))
    let R := fun x => joDiv F (X x,N x) (fun j => E j x) (A x) (a x • g x)
      (fun i => a x • B x i + D a x ((s⁻¹ • Q) (E i x)) • g x)
    MemLp (fun x => joArea X x * R x) q μ ∧
    ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      IntegrableOn (fun x => joArea X x * joP F (X x,N x) (svGrad X ψ x) (a x • g x)) U ∧
      (∫ x in U, ψ x * (joArea X x * R x)) =
        -(∫ x in U, joArea X x * joP F (X x,N x) (svGrad X ψ x) (a x • g x)) := by
  intro g B A R
  let L := s⁻¹ • Q
  let p := fun j x => D H x (Q (E j x))
  let dp := nhSlopePartial Q E H W
  let u := fun j x => a x * p j x
  let du := fun x k j => a x * dp x k j + D a x (b k) * p j x
  obtain ⟨C,hC⟩ := ha
  have hw' (j k) : nhWeakDisk r q (b k) (u j) (fun x => du x k j) :=
    band_height_lip_mul hp (nh_trace_slope_disk hp hw hE Q j k) hC hd
  have hh' := band_frame_flux_disk (Q := L) hc hi hN hn ht hg hh hq hE he hT hp hw'
  have hu : (fun x => ∑ j, u j x • E j x) = fun x => a x • g x := by
    funext x
    simp only [u,p,g,nhChartGradient,mul_smul,Finset.smul_sum]
  have hA : (fun x j => D N x (L (E j x))) = A := by
    funext x j
    simp only [L,A,smul_apply,Pi.smul_apply,map_smul]
  let R' := fun x => joDiv F (X x,N x) (fun j => E j x) (A x) (a x • g x)
    (nhHessianColumn L E x (fun j => u j x) (du x))
  have heq : R' =ᵐ[μ] R := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hf := (he x (ball_subset_closedBall hx)).self_of_nhds
    have hg' : (fun j => ⟪g x,E j x⟫) = fun j => p j x := by
      funext j
      simp only [g,nhChartGradient,p,sum_inner,real_inner_smul_left,orthonormal_iff_ite.mp hf,
        mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    unfold R' R
    congr 1
    funext i
    refine (band_height_column_mul L E x (fun j => p j x) (dp x) (a x) (D a x) i).trans ?_
    unfold B L
    rw [band_height_column_scale, Pi.smul_apply, hg']
    rfl
  change MemLp (fun x => joArea X x * joDiv F (X x,N x) (fun j => E j x)
      ((fun y j => D N y (L (E j y))) x) ((fun y => ∑ j, u j y • E j y) x)
      (nhHessianColumn L E x (fun j => u j x) (du x))) q μ ∧ _ at hh'
  have hs₁ := hh'.1
  have hs₂ := hh'.2
  simp only [congrFun hu,congrFun hA] at hs₁ hs₂
  refine ⟨MemLp.ae_eq ?_ hs₁,?_⟩
  · filter_upwards [heq] with x hx using congrArg (joArea X x * ·) hx
  · intro ψ hψ hs ht'
    obtain ⟨hI,hJ⟩ := hs₂ ψ hψ hs ht'
    refine ⟨hI,Eq.trans ?_ hJ⟩
    apply integral_congr_ae
    filter_upwards [heq] with x hx using congrArg (fun z => ψ x * (joArea X x * z)) hx.symm

end RemovableSingularityLean.Weights
