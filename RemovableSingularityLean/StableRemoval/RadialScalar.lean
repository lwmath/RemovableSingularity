/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialFlux
public import RemovableSingularityLean.StableRemoval.FullTurnGamma
import RemovableSingularityLean.LocalGeometry.SVCover
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import RemovableSingularityLean.RemovalCriteria.GrowthRadialIBP
import RemovableSingularityLean.RemovalCriteria.GrowthRadialTest
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Radial integration by parts for a signed Lipschitz scalar

§7. The trace is independent of the polar frame.
Thus the first-order density is continuous on the jet bundle and
the compact smooth approximation passes to the limit.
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
open InnerProductSpace
local notation "D" => fderiv ℝ

private theorem radial_trace_continuous {S : Set E3} {N e : E3 → E3}
    (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y))
    (he : ∀ y ∈ S, ‖e y‖ = 1 ∧ ⟪N y,e y⟫ = 0) :
    ContinuousOn (fun x => let E := fluxOrientedFrame (N x) (e x)
      ∑ i, ⟪E i,svShape S N x (E i)⟫) S := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have ht := full_turn_shape_continuous hs hc hn
  have hb : ContinuousOn (fun x => ∑ i, ⟪b i,svShape S N x (b i)⟫) S :=
    continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.inner (𝕜 := ℝ) (ht.clm_apply continuousOn_const)
  refine hb.congr fun x hx => ?_
  let E := fluxOrientedFrame (N x) (e x)
  let a : Fin 3 → E3 := ![E 0,E 1,N x]
  have hN := (hn x hx).1
  obtain ⟨ho,hu⟩ := flux_oriented_frame hN (he x hx).1 (he x hx).2
  have hnu (i) : ⟪E i,N x⟫ = 0 := (real_inner_comm _ _).trans (hu i)
  have hor : Orthonormal ℝ a := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [a,E,orthonormal_iff_ite.mp ho,hu,hnu,hN,ho.1]
  let c := OrthonormalBasis.mk hor
    (hor.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  have hzero : svShape S N x (N x) = 0 := by
    change fderivWithin ℝ N S x (N x - ⟪N x,N x⟫ • N x) = 0
    simp [hN]
  have h := (LinearMap.trace_eq_sum_inner (svShape S N x).toLinearMap c).symm.trans
    (LinearMap.trace_eq_sum_inner _ b)
  rw [Fin.sum_univ_three] at h
  have hco : ⇑c = a := OrthonormalBasis.coe_mk _ _
  have hc₂ : a 2 = N x := rfl
  simp only [hco,hc₂,ContinuousLinearMap.coe_coe,hzero,inner_zero_right,add_zero] at h
  rw [Fin.sum_univ_two]
  exact h

private theorem radial_scalar_derivative {x : E3} {f : E3 → ℝ} (hx : x ≠ 0)
    (hf : ContDiff ℝ 1 f) (n : E3) (t : ℝ) :
    let u := fun y => ‖y‖ ^ (-2 : ℝ) * f y
    ⟪x,svProj n (gradient u x)⟫ + u x * (2 - t * ⟪x,n⟫) =
      ‖x‖ ^ (-2 : ℝ) * (⟪x,svProj n (gradient f x)⟫ +
        f x * (2 * (⟪x,n⟫ / ‖x‖)^2 - t * ⟪x,n⟫)) := by
  intro u
  have hd := (hasFDerivAt_radialPower hx (-2)).fun_mul
    (hf.differentiable one_ne_zero x).hasFDerivAt
  unfold radialPower at hd
  have hp : ⟪x,svProj n x⟫ = ‖x‖^2 - ⟪x,n⟫^2 := by
    change ⟪x,x - ⟪n,x⟫ • n⟫ = _
    rw [inner_sub_right,real_inner_self_eq_norm_sq,real_inner_smul_right,
      real_inner_comm x n,sq ⟪x,n⟫]
  have he (v : E3 → ℝ) : ⟪x,svProj n (gradient v x)⟫ = D v x (svProj n x) := by
    rw [← tube_proj_inner,real_inner_comm,inner_gradient_left]
  rw [he,he]
  unfold u
  rw [hd.fderiv,Real.rpow_sub (norm_pos_iff.mpr hx) (-2) 2,Real.rpow_two]
  simp only [add_apply,smul_apply,smul_eq_mul,innerSL_apply_apply,hp]
  have hr := norm_ne_zero_iff.mpr hx
  field_simp
  ring

theorem radial_scalar_ibp {S : Set E3} {N e : E3 → E3} {f : E3 → ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hc : ContinuousOn N S)
    (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y))
    (he : ∀ y ∈ S, ‖e y‖ = 1 ∧ ⟪N y,e y⟫ = 0)
    (hl : ∃ K, LipschitzOnWith K f S) (hk : HasCompactSupport (S.domRestrict f)) :
    let E := fun x => fluxOrientedFrame (N x) (e x)
    let T := fun x => ∑ i, ⟪E x i,svShape S N x (E x i)⟫
    let V := fun x => ⟪x,gapBaseGradient S f x⟫ +
      f x * (2 * (⟪x,N x⟫ / ‖x‖)^2 - T x * ⟪x,N x⟫)
    IntegrableOn V S μ ∧ (∫ x in S, V x ∂μ) = 0 := by
  intro E T V
  have h₀ : (0:E3) ∉ P₀ := fun h => h.2 rfl
  obtain ⟨v,hv,hlim⟩ := full_turn_lip_approx hs (isOpen_ball.sdiff isClosed_singleton)
    hp.1 h₀ hl hk
  let J := fun q : E3 × (ℝ × E3) => ⟪q.1,q.2.2⟫ +
    q.2.1 * (2 * (⟪q.1,N q.1⟫ / ‖q.1‖)^2 - T q.1 * ⟪q.1,N q.1⟫)
  have hT : ContinuousOn T S := radial_trace_continuous hs hc hn he
  have hJ : ContinuousOn J (S ×ˢ univ) := by
    have hx : MapsTo (fun q : E3 × (ℝ × E3) => q.1) (S ×ˢ univ) S := fun _ h => h.1
    have h₁ : ContinuousOn (fun q : E3 × (ℝ × E3) => ⟪q.1,N q.1⟫) (S ×ˢ univ) :=
      continuousOn_fst.inner (𝕜 := ℝ) (hc.comp continuousOn_fst hx)
    have h₂ := h₁.div continuousOn_fst.norm (fun _ h =>
      norm_ne_zero_iff.mpr (show _ ≠ (0:E3) from (hp.1 h.1).2))
    exact (continuousOn_fst.inner (𝕜 := ℝ) continuousOn_snd.snd).add
      (continuousOn_snd.fst.mul ((continuousOn_const.mul (h₂.pow 2)).sub
        ((hT.comp continuousOn_fst hx).mul h₁)))
  obtain ⟨_,hi,ht⟩ := hlim J hJ (by intro x _; simp [J])
  let W := fun (u : E3 → ℝ) x => J (x,u x,gapBaseGradient S u x)
  have hm := measurableSet_gap_surface hs
  have hcov := sv_cover hs isOpen_univ (hc.mono inter_subset_left) (fun y hy => hn y hy.1)
  rw [inter_univ] at hcov
  have hE (x) (hx : x ∈ S) : Orthonormal ℝ (E x) ∧ ∀ i, ⟪N x,E x i⟫ = 0 :=
    flux_oriented_frame (hn x hx).1 (he x hx).1 (he x hx).2
  have hz (m) : (∫ x in S, W (v m) x ∂μ) = 0 := by
    obtain ⟨hf,hk',ht'⟩ := hv m
    let u := fun y => ‖y‖ ^ (-2 : ℝ) * v m y
    have hu : ContDiff ℝ 1 u := by
      refine contDiff_iff_contDiffAt.mpr fun x => ?_
      by_cases hx : x ∈ tsupport (v m)
      · have hne : x ≠ 0 := (ht' hx).2
        exact ((contDiffAt_norm ℝ hne).rpow_const_of_ne (norm_ne_zero_iff.mpr hne)).mul
          hf.contDiffAt
      refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
      simp [u,image_eq_zero_of_notMem_tsupport hy]
    have hsub : tsupport u ⊆ tsupport (v m) := by
      refine closure_mono fun x hx h => hx ?_
      simp [u,h]
    obtain ⟨_,hzero⟩ := growth_radial_ibp hm hcov hE (hp.isCompact_inter hk' ht')
      inter_subset_left hu (inter_subset_inter_right S hsub)
    have hident : EqOn (fun x => ⟪x,svProj (N x) (gradient u x)⟫ +
        u x * (2 - T x * ⟪x,N x⟫)) (fun x => ‖x‖ ^ (-2 : ℝ) * W (v m) x) S := by
      intro x hx
      obtain ⟨g,hg,hng⟩ := flux_normal_chart hs hx (hc x hx)
        (by filter_upwards [self_mem_nhdsWithin] with y hy using hn y hy)
      have hgrad : gapBaseGradient S (v m) x = svProj (N x) (gradient (v m) x) := by
        rw [higher_gradient_local hs hx hg (hf.differentiable one_ne_zero x),
          hng.self_of_nhdsWithin hx]
        rfl
      dsimp only [W,J]
      rw [hgrad]
      exact radial_scalar_derivative (show x ≠ 0 from (hp.1 hx).2) hf _ _
    rw [(full_turn_radial_change hm _).2,← setIntegral_congr_fun hm hident]
    exact hzero
  exact ⟨hi,tendsto_nhds_unique ht (tendsto_const_nhds.congr (fun m => (hz m).symm))⟩

end RemovableSingularityLean.StableRemoval
