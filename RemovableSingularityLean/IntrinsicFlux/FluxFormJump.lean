/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAngularLipschitz
public import RemovableSingularityLean.IntrinsicFlux.FluxOrbitChord
public import RemovableSingularityLean.IntrinsicFlux.FluxNormalBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jump of the corrected one-form

§5. For two incident directions and the same local
normal, compare the two evaluations on an interface tangent. The
constant is independent of the full ambient derivative bound.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ

local notation "K" => closedBall (0 : E3) (1 / 2)

/-- The corrected one-form expressed using a single local equation. -/
@[expose] noncomputable def fluxOneForm (B : Data → Cov) (g : E3 → ℝ) (x b : E3) : Cov :=
  let N := gapLocalNormal g
  (B ((x,N x),fluxOrientedFrame (N x) b)).comp (fderiv ℝ N x)

theorem flux_form_jump {B : Data → Cov} {M : ℝ} (hb : ContDiff ℝ ∞ B) (hm : 0 < M)
    (hM : ∀ p ∈ fluxFrames, ‖fluxAngularD B p‖ ≤ 2*M)
    {S : Set E3} {g : E3 → ℝ} {x b c w : E3} (hs : embedded_surface S)
    (hx : x ∈ S) (hx' : x ∈ K) (hg : defines_surface_at 2 g S x)
    (h₁ : ‖b‖ = 1) (h₂ : ‖c‖ = 1) (hw : ‖w‖ = 1)
    (ht₁ : ⟪gapLocalNormal g x,b⟫ = 0) (ht₂ : ⟪gapLocalNormal g x,c⟫ = 0)
    (ht : ⟪gapLocalNormal g x,w⟫ = 0) :
    |fluxOneForm B g x b w - fluxOneForm B g x c w| ≤
      π * M * ‖b-c‖ * gapBaseCurvature S x := by
  let n := gapLocalNormal g x
  let p : Data := ((x,n),fluxOrientedFrame n b)
  let q : Data := ((x,n),fluxOrientedFrame n c)
  have hn : ‖n‖ = 1 := (gap_local_normal_eventually hg).self_of_nhds.2.1
  obtain ⟨he,hperp⟩ := flux_oriented_frame hn h₁ ht₁
  have hp : p ∈ fluxFrames := flux_frames_mem hx' hn he hperp
  obtain ⟨t,heq,hch⟩ := flux_orbit_chord hn h₁ ht₁ h₂ ht₂
  have h : ‖B p - B q‖ ≤ π * M * ‖b-c‖ := by
    have hu := flux_angular_lipschitz hb hM hp t
    rw [show fluxOrbit p t = q from Prod.ext rfl heq] at hu
    refine hu.trans ((mul_le_mul_of_nonneg_left hch (by positivity : 0 ≤ 2*M)).trans ?_)
    exact le_of_eq (by ring)
  rw [← Real.norm_eq_abs]
  exact ((B p - B q).le_of_opNorm_le h (fderiv ℝ (gapLocalNormal g) x w)).trans
    (mul_le_mul_of_nonneg_left (flux_normal_bound hs hx hg ht hw) (by positivity))

end RemovableSingularityLean.IntrinsicFlux
