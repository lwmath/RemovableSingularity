/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRatioSpin
public import RemovableSingularityLean.IntrinsicFlux.FluxFrameRates
public import RemovableSingularityLean.IntrinsicFlux.FluxNormalBound
import RemovableSingularityLean.IntrinsicFlux.FluxFrameRemainder
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Positivity

/-!
# The two derivatives of the logarithmic anisotropy factor

§5. The geodesic direction has zero rotation.
The transverse rotation is the divergence of that direction.
Removing both rotations leaves only the first derivatives
in position, normal and the normal components of the frame.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem flux_ratio_rates {F : E3 → E3 → ℝ} {l M : ℝ} {S : Set E3} {g : E3 → ℝ}
    {γ V : ℝ → E3} {t m L : ℝ} {E : Fin 2 → E3 → E3}
    (hl : 0 < l) (hs : embedded_surface S) (hg : defines_surface_at 2 g S (γ t))
    (hu : MassUnitAt S γ V t) (hm : ∀ᶠ r in 𝓝 t, γ r ∈ S)
    (hr : ∀ᶠ r in 𝓝 t, E 0 (γ r) = V r)
    (hd : ∀ i, DifferentiableAt ℝ (E i) (γ t))
    (hdiv : fluxHasDiv S (E 0) (γ t) m)
    (he : ∀ᶠ y in 𝓝[S] (γ t), Orthonormal ℝ (fun i => E i y))
    (ht : ∀ᶠ y in 𝓝[S] (γ t), ∀ i, ⟪gapLocalNormal g y,E i y⟫ = 0)
    (hP : (frameHessian (F (γ t)) (gapLocalNormal g (γ t)) (fun i => E i (γ t))).IsSymm)
    (hell : frameElliptic l M
      (frameHessian (F (γ t)) (gapLocalNormal g (γ t)) (fun i => E i (γ t))))
    (hb : DifferentiableAt ℝ (fluxFrameRatio F) ((γ t,gapLocalNormal g (γ t)),fun i => E i (γ t)))
    (hL : ‖D (fluxFrameRatio F) ((γ t,gapLocalNormal g (γ t)),fun i => E i (γ t))‖ ≤ L) :
    let x := γ t
    let N := gapLocalNormal g
    let e := fun i => E i x
    let p : Data := ((x,N x),e)
    let k := gapBaseCurvature S x
    let P := fluxFrameP F p
    let B := fun y => fluxFrameRatio F ((y,N y),fun i => E i y)
    DifferentiableAt ℝ B x ∧
      |D B x (e 0)| ≤ L * (1+k) ∧ |D B x (e 1) + m * (P 0 1 / P 1 1)| ≤ L * (1+k) := by
  intro x N e p k P B
  have he' := he.self_of_nhdsWithin hu.1
  have ht' := ht.self_of_nhdsWithin hu.1
  obtain ⟨hc,h₀,h₁⟩ := flux_frame_rates hs hg hu hm hr (hd 0) hdiv he' ht'
  obtain ⟨hN,hn,_⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have hN := hN.differentiableAt one_ne_zero
  have hL' := (norm_nonneg _).trans hL
  have hk (i) : ‖D N x (e i)‖ ≤ k := flux_normal_bound hs hu.1 hg (ht' i) (he'.1 i)
  let q : E3 → Data := fun y => ((y,N y),fun i => E i y)
  let Y := ContinuousLinearMap.pi (fun i => D (E i) x)
  let R := ((ContinuousLinearMap.id ℝ E3).prod (D N x)).prod Y
  have hY : HasFDerivAt (fun y i => E i y) Y x :=
    hasFDerivAt_pi.mpr fun i => (hd i).hasFDerivAt
  have hq : HasFDerivAt q R x := ((hasFDerivAt_id x).prodMk hN.hasFDerivAt).prodMk hY
  have hb' : DifferentiableAt ℝ (fluxFrameRatio F) (q x) := hb
  have hcB : HasFDerivAt B ((D (fluxFrameRatio F) p).comp R) x := hb'.hasFDerivAt.comp x hq
  have hspin := flux_ratio_spin hl hn he' ht' hP hell hb
  have h (i) :
      |D B x (e i) + ⟪D (E 0) x (e i),e 1⟫ * (P 0 1 / P 1 1)| ≤ L * (1+k) := by
    let w := e i
    let r := ⟪D (E 0) x w,e 1⟫
    have hu' : ‖w‖ = 1 := he'.1 i
    have hm' : ‖R w - r • fluxSpin p‖ ≤ 1 + ‖D N x w‖ := by
      change ‖((w,D N x w),Y w) - r • ((0,0),![E 1 x,-E 0 x])‖ ≤ _
      simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
        smul_zero,sub_zero,max_le_iff,hu']
      refine ⟨⟨le_add_of_nonneg_right (norm_nonneg _), le_add_of_nonneg_left zero_le_one⟩,
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_⟩
      exact (flux_frame_remainder hu.1 (hc i) hn hN hd he ht j).trans
        (le_add_of_nonneg_left zero_le_one)
    have h' := ((D (fluxFrameRatio F) p).le_of_opNorm_le hL (R w - r • fluxSpin p)).trans
      (mul_le_mul_of_nonneg_left (hm'.trans (add_le_add_right (hk i) 1)) hL')
    change D (fluxFrameRatio F) p (fluxSpin p) = -(P 0 1 / P 1 1) at hspin
    rw [map_sub,map_smul,hspin,smul_eq_mul,mul_neg,sub_neg_eq_add,Real.norm_eq_abs] at h'
    rw [hcB.fderiv,ContinuousLinearMap.comp_apply]
    exact h'
  have ha := h 0
  have hβ := h 1
  rw [h₀,zero_mul,add_zero] at ha
  rw [h₁] at hβ
  exact ⟨hcB.differentiableAt,ha,hβ⟩
end RemovableSingularityLean.IntrinsicFlux
