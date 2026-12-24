/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialStationary
import RemovableSingularityLean.IntrinsicFlux.FluxNormalBound
import RemovableSingularityLean.LocalGeometry.LogGapNormalEnergySign
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radial derivative of the actual coefficient on a stationary surface

§7. The derivative in the position variable enters the
bounded radial error. In the rotational term the radial component
of the angular connection vanishes, leaving only the height factor.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "D" => fderiv ℝ
local notation "Cov" => E3 →L[ℝ] ℝ

/-- The two angular covectors, prior to freezing their position. -/
@[expose] noncomputable def radialMotion (F : E3 → E3 → ℝ) (S : Set E3)
    (N e : E3 → E3) (x : E3) : ℝ :=
  let E := fluxOrientedFrame (N x) (e x)
  let A := svShape S N x
  (‖x‖ * radialSpeed N x) *
    (fluxLFrame F ((x,N x),E) (A (E 0)) + fluxBetaSphere F (x,N x) (A (E 1)))

private theorem radial_shape_apply {S : Set E3} {N : E3 → E3} {g : E3 → ℝ} {x w : E3}
    (hx : x ∈ S) (hg : defines_surface_at 2 g S x) (hN : N =ᶠ[𝓝[S] x] gapLocalNormal g)
    (ht : ⟪N x,w⟫ = 0) : svShape S N x w = D (gapLocalNormal g) x w := by
  obtain ⟨hd,h₀,_,hperp⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have hw : w ∈ tangentConeAt ℝ S x := by
    rw [gap_tangentConeAt_eq hx hg h₀ (fun z => (hperp z).mp)]
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [← hN.self_of_nhdsWithin hx,ht]
  have hp : svProj (N x) w = w := by
    change w - ⟪N x,w⟫ • N x = w
    rw [ht,zero_smul,sub_zero]
  have hD := hd.differentiableAt one_ne_zero
  rw [svShape,ContinuousLinearMap.comp_apply,hp,hN.fderivWithin_eq_of_mem hx]
  exact (hD.differentiableWithinAt (s := S)).hasFDerivWithinAt.unique_on
    hD.hasFDerivAt.hasFDerivWithinAt hw

private theorem radial_motion_error {r γ m j u a t b c κ M : ℝ}
    (hr : 0 ≤ r) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hu : |u| ≤ κ)
    (hb : |b| ≤ M) (hc : |c| ≤ M) (hm : r*γ*m = 0 - j*u)
    (ha : a - m*b = t + c) :
    |r*γ*a - r*γ*t| ≤ M * (r + |j| * κ) := by
  have h : r*γ*a - r*γ*t = r*γ*c - j*u*b := by
    rw [show a = t + c + m*b by linarith only [ha],show j*u = -(r*γ*m) by linarith only [hm]]
    ring
  rw [h]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg hγ,mul_add,
    mul_comm M r,mul_comm M (|j| * κ)]
  exact add_le_add (mul_le_mul (mul_le_of_le_one_right hr hγ') hc (abs_nonneg _) hr)
    (mul_le_mul (mul_le_mul_of_nonneg_left hu (abs_nonneg _)) hb (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans hu)))

theorem radial_motion_bound {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → L ≤ F y n)
    (hh : ∀ y ∈ U, ∀ z : E3, ∀ t : ℝ, F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w : E3, ⟪n,w⟫ = 0 →
      L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {M : ℝ} (hM : 0 < M) (hbd : ∀ p ∈ fluxFrames, ContDiffAt ℝ 1 (radialFrameA F) p ∧
        ‖D (radialFrameA F) p‖ ≤ M ∧ |fluxRadialError F p| ≤ M)
    {S : Set E3} {N e : E3 → E3}
    (hs : embedded_surface S) (hstat : massStationary F S) (hc : ContinuousOn N S)
    (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y))
    (he : ∀ y ∈ S, ‖e y‖ = 1 ∧ ⟪N y,e y⟫ = 0)
    (hγ : ∀ y ∈ S, radialSpeed N y • (‖y‖ • tubeCross (N y) (e y)) = tubeCross (N y) y)
    {x : E3} (hx : x ∈ S) (hx' : x ≠ 0) (hr : x ∈ closedBall (0:E3) (1/2)) :
    |⟪gapBaseGradient S (radialA F N e) x,svProj (N x) x⟫ - radialMotion F S N e x| ≤
      M * (‖x‖ + |⟪x,N x⟫| * gapBaseCurvature S x) := by
  have hk := gapBaseCurvature_nonneg S x
  have hdir := radial_direction (hn x hx).1 (he x hx).2 (hγ x hx)
  rcases (show 0 ≤ radialSpeed N x from Real.sqrt_nonneg _).eq_or_lt with hz|hp
  · rw [hdir,radialMotion,← hz,zero_smul,inner_zero_right,mul_zero,zero_mul,sub_zero,abs_zero]
    positivity
  obtain ⟨g,hg,hN⟩ := flux_normal_chart hs hx (hc x hx)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using hn y hy)
  let n := gapLocalNormal g
  let E := fluxOrientedFrame (N x) (e x)
  let p := radialChartData n x
  let b := radialFrameA F ∘ radialChartData n
  have hnx : n x = N x := (hN.self_of_nhdsWithin hx).symm
  have hu : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1 := (gap_local_normal_eventually hg).mono fun _ h => h.2.1
  have hd : DifferentiableAt ℝ n x :=
    (gap_local_normal_eventually hg).self_of_nhds.1.differentiableAt one_ne_zero
  have hr' : ‖svProj (n x) x‖ = ‖x‖ * radialSpeed N x := by
    rw [hnx]
    exact (radial_chart_eq (n := N) (e := e) hx' (hn x hx).1 (he x hx).1
      (he x hx).2 (hγ x hx) hp).1
  have hne : svProj (n x) x ≠ 0 := by
    rw [← norm_pos_iff,hr']
    exact mul_pos (norm_pos_iff.mpr hx') hp
  have he' := radial_chart_local hx' hc hx hn he hγ hp hN
  have hE : (fun i => radialChart n i x) = E := he'.self_of_nhdsWithin hx
  have h₀ : radialChart n 0 x = E 0 := congrFun hE 0
  have h₁ : radialChart n 1 x = E 1 := congrFun hE 1
  have hP : p = ((x,N x),E) := by unfold p radialChartData; rw [hnx,hE]
  have hy : p ∈ fluxFrames := by
    obtain ⟨ho,ht⟩ := flux_oriented_frame (hn x hx).1 (he x hx).1 (he x hx).2
    rw [hP]
    exact flux_frames_mem hr (hn x hx).1 ho ht
  obtain ⟨hφ,hφ',he₀⟩ := hbd p hy
  obtain ⟨hq,hspin,hm⟩ := radial_velocity hu hd hne
  have hb' : DifferentiableAt ℝ b x :=
    (hφ.differentiableAt one_ne_zero).comp (f := radialChartData n) x hq
  have hag : radialA F N e =ᶠ[𝓝[S] x] b := by
    have hg' : ContinuousWithinAt (radialSpeed N) S x :=
      (continuousWithinAt_const.sub
        (((continuousWithinAt_id.inner (𝕜 := ℝ) (hc x hx)).div
          continuousAt_id.norm.continuousWithinAt (norm_ne_zero_iff.mpr hx')).pow 2)).sqrt
    filter_upwards [he',hN,hg'.eventually (lt_mem_nhds hp)] with y hy hyN hyp
    have hny : n y = N y := hyN.symm
    rw [radialA,ite_eq_right (show 0 < radialSpeed N y from hyp).ne']
    unfold b
    rw [Function.comp_apply,radialChartData,hny,hy]
    rfl
  obtain ⟨ho,ht⟩ := flux_oriented_frame (hn x hx).1 (he x hx).1 (he x hx).2
  have htw : ⟪n x,E 0⟫ = 0 := by rw [hnx]; exact ht 0
  have hgrad : ⟪gapBaseGradient S (radialA F N e) x,E 0⟫ = D b x (E 0) :=
    radial_gradient_apply hs hx hg htw (hb'.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
      hag (hag.self_of_nhdsWithin hx))
  have hg' : ⟪gapBaseGradient S (radialA F N e) x,svProj (N x) x⟫ =
      ‖x‖ * radialSpeed N x * D b x (E 0) := by
    rw [hdir,real_inner_smul_right,real_inner_smul_right,← hgrad]
    change radialSpeed N x * (‖x‖ * ⟪_,E 0⟫) = _
    ring
  have hrot := (hm (E 0) (ho.1 0)).1
  have hperp : ⟪E 0,E 1⟫ = 0 := ho.2 (by decide : (0 : Fin 2) ≠ 1)
  rw [hr',h₁,hperp,hnx] at hrot
  have hcurv : |⟪D n x (E 0),E 1⟫| ≤ gapBaseCurvature S x := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [show ‖E 1‖ = 1 from ho.1 1,mul_one]
    exact flux_normal_bound hs hx hg htw (ho.1 0)
  have hc' : |D (radialFrameA F) p (fluxSpin p)| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact ((D (radialFrameA F) p).le_of_opNorm_le hφ' _).trans
      (mul_le_of_le_one_right hM.le hspin)
  have hs' := radial_stationary_derivative hL hb hh hf hell hs hstat hx hr hg hne
    (hφ.differentiableAt one_ne_zero)
  change D b x (radialChart n 0 x) - ⟪D (radialChart n 0) x (radialChart n 0 x),
    radialChart n 1 x⟫ * D (radialFrameA F) p (fluxSpin p) =
      fluxLFrame F p (D n x (radialChart n 0 x)) +
        fluxBetaSphere F (x,n x) (D n x (radialChart n 1 x)) + fluxRadialError F p at hs'
  rw [h₀,h₁,hnx] at hs'
  have hbnd := radial_motion_error (norm_nonneg x) hp.le
    (show radialSpeed N x ≤ 1 from Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _)))
    hcurv hc' he₀ hrot hs'
  have hA (i) : svShape S N x (E i) = D n x (E i) := radial_shape_apply hx hg hN (ht i)
  rw [hg']
  change |‖x‖ * radialSpeed N x * D b x (E 0) - ‖x‖ * radialSpeed N x *
    (fluxLFrame F ((x,N x),E) (svShape S N x (E 0)) +
      fluxBetaSphere F (x,N x) (svShape S N x (E 1)))| ≤ _
  rw [hA,hA,← hP]
  exact hbnd

end RemovableSingularityLean.StableRemoval
