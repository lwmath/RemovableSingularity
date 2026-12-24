/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialLastMem
public import RemovableSingularityLean.IntrinsicFlux.FluxIntrinsicRatio
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Ring

/-!
# The last norm in physical variables

§7. Both norms use the intrinsic Hessian of
the original integrand. The sign of the normal disappears by
evenness, and the same weight is used in both integrals.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory Asymptotics
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux Weights
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => radialMeasure
local notation "Cov" => E3 →L[ℝ] ℝ
open scoped Matrix
open InnerProductSpace Real

private theorem radial_last_difference (F : E3 → E3 → ℝ) (N e : E3 → E3)
    (S : Set E3) (f W : E3 → ℝ) (θ : ℝ) (x : E3) :
    let Y := radialWeighted F N (fun y => fluxOrientedFrame (N y) (e y)) f
    Y (radialGamma F S N e W θ) x - θ • Y (radialX F S N e) x = Y (bandZ S W θ) x := by
  intro Y
  ext i
  simp only [Y,radialWeighted,radialGamma,inner_add_right,real_inner_smul_right,
    PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Matrix.mulVec,
    dotProduct,Fin.sum_univ_two]
  ring

theorem radial_last_norms {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hh : ∀ y z : E3, ∀ t : ℝ, F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S : Set E3} {N e : E3 → E3}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (he : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0)
    (hγ : ∀ x ∈ S, radialSpeed N x • (‖x‖ • tubeCross (N x) (e x)) = tubeCross (N x) x)
    (hme : AEStronglyMeasurable e ((μ).restrict S))
    {D : Set E3} {W χ : E3 → ℝ} (hw : ∀ x ∈ D, 0 < W x)
    (hreg : bandRegular E3 S D W)
    (hz : ∀ x ∈ S, x ∉ D → χ =ᶠ[𝓝[S] x] fun _ => 0) (θ b : ℝ) :
    let f := radialLastTest F N e W χ θ b
    let Γ := radialGamma F S N e W θ
    let Y := radialWeighted F N (fun x => fluxOrientedFrame (N x) (e x)) f
    let Q := fun V : E3 → E3 => fun x => f x^2 * ⟪fluxIntrinsicTensor F S x (V x),V x⟫
    ContinuousOn f S → HasCompactSupport (S.domRestrict f) →
      ∃ (hY : MemLp (Y Γ) 2 ((μ).restrict S))
        (hX : MemLp (Y (radialX F S N e)) 2 ((μ).restrict S)),
        IntegrableOn (Q Γ) S μ ∧ IntegrableOn (Q (bandZ S W θ)) S μ ∧
        ‖hY.toLp _‖ = √(∫ x in S, Q Γ x ∂μ) ∧
        ‖hY.toLp _ - θ • hX.toLp _‖ = √(∫ x in S, Q (bandZ S W θ) x ∂μ) := by
  intro f Γ Y Q hfc hk
  let Z := bandZ S W θ
  let ν := (μ).restrict S
  obtain ⟨hY,hX⟩ := radial_last_mem hL hf hell hs hp hc hn he hγ hme hw hreg hz θ b hfc hk
  have ht (x) (hx : x ∈ S) : ⟪N x,Γ x⟫ = 0 :=
    (radial_gamma F e W θ hs hc hn hx (norm_pos_iff.mpr (hp.1 hx).2)).1
  have ht' (x) (hx : x ∈ S) : ⟪N x,Z x⟫ = 0 := by
    have hu := ht x hx
    simp only [Γ,radialGamma,inner_add_right,real_inner_smul_right,
      radial_X_tangent F e hs hc hn hx,mul_zero,add_zero] at hu
    exact hu
  have hnorm (V : E3 → E3) (hv : ∀ x ∈ S, ⟪N x,V x⟫ = 0)
      (g : Lp (EuclideanSpace ℝ (Fin 2)) 2 ν) (hg : ⇑g =ᵐ[ν] Y V) :
      IntegrableOn (Q V) S μ ∧ ‖g‖ = √(∫ x in S, Q V x ∂μ) := by
    have heq : (fun x => ⟪g x,g x⟫) =ᵐ[ν] Q V := by
      filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs),hg] with x hx h
      obtain ⟨u,hu,hN⟩ := flux_normal_chart hs hx (hc x hx)
        (by filter_upwards [self_mem_nhdsWithin] with y hy using hn y hy)
      have hnx := (hn x hx).1
      have hF := hf x (hp.1 hx).1 (N x) (norm_ne_zero_iff.mp (hnx.trans_ne one_ne_zero))
      obtain ⟨ho,hu'⟩ := flux_oriented_frame hnx (he x hx).1 (he x hx).2
      rw [h]
      unfold Q
      rw [flux_intrinsic_tensor_eq hs hx hu (hh x),← hN.self_of_nhdsWithin hx,
        fluxTensor,toDual_symm_apply]
      exact radial_weighted_point (F := F) (n := N)
        (e := fun y => fluxOrientedFrame (N y) (e y)) («U» := V) (V := V)
        (x := x) hL hF (hell x (hp.1 hx).1 _ hnx).2.2 hnx ho hu' (hv x hx) (hv x hx) f
    refine ⟨(MeasureTheory.L2.integrable_inner (𝕜 := ℝ) g g).congr heq,?_⟩
    rw [← integral_congr_ae heq,← MeasureTheory.L2.inner_def,real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨hi,hg⟩ := hnorm Γ ht _ hY.coeFn_toLp
  have hd : ⇑(hY.toLp _ - θ • hX.toLp _) =ᵐ[ν] Y Z := by
    filter_upwards [Lp.coeFn_sub (hY.toLp _) (θ • hX.toLp _),Lp.coeFn_smul θ (hX.toLp _),
      hY.coeFn_toLp,hX.coeFn_toLp] with x hx hx' hy hz'
    rw [hx,Pi.sub_apply,hx',Pi.smul_apply,hy,hz']
    exact radial_last_difference F N e S f W θ x
  obtain ⟨hi',hg'⟩ := hnorm Z ht' _ hd
  exact ⟨hY,hX,hi,hi',hg,hg'⟩

end RemovableSingularityLean.StableRemoval
