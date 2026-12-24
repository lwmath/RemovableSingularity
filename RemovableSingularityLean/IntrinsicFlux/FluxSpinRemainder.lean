/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxSpin
public import RemovableSingularityLean.IntrinsicFlux.FluxFrameRemainder
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Positivity

/-!
# The contribution from rotation of the frame

§5. Subtract the infinitesimal rotation from the
derivative in position, normal and frame variables. The residual
has norm at most one plus the size of the normal derivative.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ

local notation "D" => fderiv ℝ

/-- The ambient covector evaluated along the given frame field. -/
@[expose] noncomputable def fluxMovingCovector (B : Data → Cov) (N : E3 → E3)
    (E : Fin 2 → E3 → E3) (y : E3) : Cov := B ((y,N y),fun i => E i y)

theorem flux_spin_remainder {B : Data → Cov} {S : Set E3} {x w : E3}
    {N : E3 → E3} {E : Fin 2 → E3 → E3} {L : ℝ} (hb : ContDiff ℝ ∞ B)
    (hx : x ∈ S) (hw : w ∈ tangentConeAt ℝ S x) (hu : ‖w‖ = 1)
    (hn : ‖N x‖ = 1) (hN : DifferentiableAt ℝ N x)
    (hd : ∀ i, DifferentiableAt ℝ (E i) x)
    (he : ∀ᶠ y in 𝓝[S] x, Orthonormal ℝ (fun i => E i y))
    (ht : ∀ᶠ y in 𝓝[S] x, ∀ i, ⟪N y,E i y⟫ = 0)
    (hL : ‖D B ((x,N x),fun i => E i x)‖ ≤ L) :
    let p : Data := ((x,N x),fun i => E i x)
    let m := ⟪D (E 0) x w,E 1 x⟫
    ‖D (fluxMovingCovector B N E) x w - m • fluxAngularD B p‖ ≤
      L * (1 + ‖D N x w‖) := by
  intro p m
  let q : E3 → Data := fun y => ((y,N y),fun i => E i y)
  let Y := ContinuousLinearMap.pi (fun i => D (E i) x)
  let R := ((ContinuousLinearMap.id ℝ E3).prod (D N x)).prod Y
  have hY : HasFDerivAt (fun y i => E i y) Y x :=
    hasFDerivAt_pi.mpr fun i => (hd i).hasFDerivAt
  have hq : HasFDerivAt q R x := ((hasFDerivAt_id x).prodMk hN.hasFDerivAt).prodMk hY
  have hc : D (fluxMovingCovector B N E) x = (D B p).comp R :=
    (((hb.differentiable (by simp) p).hasFDerivAt).comp x hq).fderiv
  have hm : ‖R w - m • fluxSpin p‖ ≤ 1 + ‖D N x w‖ := by
    change ‖((w,D N x w),Y w) - m • ((0,0),![E 1 x,-E 0 x])‖ ≤ _
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
      smul_zero,sub_zero,max_le_iff,hu]
    refine ⟨⟨le_add_of_nonneg_right (norm_nonneg _), le_add_of_nonneg_left zero_le_one⟩,
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_⟩
    exact (flux_frame_remainder hx hw hn hN hd he ht i).trans (le_add_of_nonneg_left zero_le_one)
  rw [hc,ContinuousLinearMap.comp_apply,flux_angular_D_spin hb,← map_smul,← map_sub]
  exact ((D B p).le_of_opNorm_le hL _).trans
    (mul_le_mul_of_nonneg_left hm ((norm_nonneg _).trans hL))

end RemovableSingularityLean.IntrinsicFlux
