/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRaise
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NormNum

/-!
# Gradients in annulus units

§7. At an interior point use the retraction of the
physical surface, transported by the dilation. This keeps the
tangent projection even if the two choices of normal differ.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set LocalGeometry OneSidedCurvature
open scoped Topology RealInnerProductSpace

theorem band_moment_annulus_gradient {S V : Set E3} {R : ℝ} {y : E3}
    (hs : embedded_surface S) (hv : embedded_surface V)
    (hR : 0 < R) (hy : y ∈ V) (hy₀ : 0 < ‖y‖)
    (hmap : ∀ z ∈ V, R • z ∈ S) (hV : ∀ᶠ z in 𝓝[S] (R • y), R⁻¹ • z ∈ V) :
    let x := R • y
    let n := gapBaseNormal S x x
    let m := gapBaseNormal V y y
    (m = n ∨ m = -n) ∧
    ∀ f : E3 → ℝ, DifferentiableWithinAt ℝ f S x →
      gapBaseGradient V (fun z => f (R • z)) y = R • gapBaseGradient S f x := by
  intro x n m
  have hx : x ∈ S := hmap y hy
  have hx₀ : 0 < ‖x‖ := by
    unfold x
    rw [norm_smul,Real.norm_of_nonneg hR.le]
    exact mul_pos hR hy₀
  obtain ⟨p,hpx,_,hm,_,hdp⟩ := band_retract hs hx hx₀
  let q := fun z => R⁻¹ • p z
  have hqy : q x = y := by unfold q;rw [hpx,inv_smul_smul₀ hR.ne']
  have hq : HasFDerivAt q (R⁻¹ • svProj n) x := hdp.const_smul R⁻¹
  have hm' : ∀ᶠ z in 𝓝 x, q z ∈ V := by
    have hc : Tendsto p (𝓝 x) (𝓝[S] x) := tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [hpx] using hdp.continuousAt.tendsto,hm⟩
    exact hc.eventually hV
  obtain ⟨g,hg,hν⟩ := exists_tangent_equation hv hy
  have hq' : Tendsto q (𝓝 x) (𝓝 y) := hqy ▸ hq.continuousAt.tendsto
  have hz : g ∘ q =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
    (hm'.and (hq'.eventually hg.2.2)).mono fun _ h => h.2.mp h.1
  have h₀ := (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x).congr_of_eventuallyEq hz
  have hd' : HasFDerivAt g (fderiv ℝ g y) (q x) := by
    rw [hqy]
    exact (hg.1.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
  have hd := hd'.comp x hq
  have hperp (w : E3) : ⟪m,svProj n w⟫ = 0 := by
    have h := ((gap_local_normal_eventually hg).self_of_nhds.2.2.2 _).mp
      (DFunLike.congr_fun (hd.unique h₀) w)
    change ⟪gapLocalNormal g y,R⁻¹ • svProj n w⟫ = 0 at h
    rw [real_inner_smul_right] at h
    unfold m
    rw [hν]
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hR.ne')
  have hm₀ : m = ⟪n,m⟫ • n := by
    have h : svProj n m = 0 := by
      apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
      rw [tube_proj_inner]
      exact hperp _
    exact sub_eq_zero.mp h
  have hn : ‖n‖ = 1 := norm_gapBaseNormal hs hx
  have hsign : m = n ∨ m = -n := by
    have ht : ‖m‖ = 1 := norm_gapBaseNormal hv hy
    have hh := congrArg norm hm₀
    rw [norm_smul,hn,ht,Real.norm_eq_abs,mul_one] at hh
    rcases abs_choice ⟪n,m⟫ with h|h
    · have ht' : ⟪n,m⟫ = 1 := h.symm.trans hh.symm
      rw [ht',one_smul] at hm₀
      exact Or.inl hm₀
    have ht' : ⟪n,m⟫ = -1 := neg_eq_iff_eq_neg.mp (h.symm.trans hh.symm)
    rw [ht',neg_one_smul] at hm₀
    exact Or.inr hm₀
  refine ⟨hsign,?_⟩
  intro f hf
  let u := fun z : E3 => f (R • z)
  have hu : DifferentiableWithinAt ℝ u V y := by
    exact hf.comp y (differentiableAt_id.const_smul R).differentiableWithinAt hmap
  have hu' := band_pullback hv hq.differentiableAt hm' (f := u) (by rwa [hqy])
  have hf' := band_pullback_proj hs hdp.differentiableAt hm (f := f)
    (by rwa [hpx]) (by rw [hpx,hdp.fderiv])
  have hcomp : (fun z => u (q z)) = fun z => f (p z) := by
    funext z
    simp only [u,q,smul_inv_smul₀ hR.ne']
  rw [hcomp,hqy,hq.fderiv] at hu'
  rw [hpx] at hf'
  have ht : ⟪n,gapBaseGradient V u y⟫ = 0 := by
    have ht' : ⟪m,gapBaseGradient V u y⟫ = 0 := by
      unfold m
      rw [gapBaseGradient,NormedSpace.normalize_eq_self_of_norm_eq_one (norm_gapBaseNormal hv hy)]
      exact tube_proj_tangent (norm_gapBaseNormal hv hy) _
    rcases hsign with h|h <;> simpa only [h,inner_neg_left,neg_eq_zero] using ht'
  apply ext_inner_right ℝ
  intro w
  have hh := DFunLike.congr_fun (hu'.unique hf') w
  change ⟪gapBaseGradient V u y,R⁻¹ • svProj n w⟫ = ⟪gapBaseGradient S f x,w⟫ at hh
  rw [real_inner_smul_right,← tube_proj_inner] at hh
  have hv' : svProj n (gapBaseGradient V u y) = gapBaseGradient V u y := by
    change gapBaseGradient V u y - ⟪n,gapBaseGradient V u y⟫ • n = _
    rw [ht,zero_smul,sub_zero]
  rw [hv'] at hh
  rw [real_inner_smul_left,← hh,mul_inv_cancel_left₀ hR.ne']

end RemovableSingularityLean.Weights
