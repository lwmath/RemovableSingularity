/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialGamma
public import RemovableSingularityLean.StableRemoval.RadialWeightedMem
public import RemovableSingularityLean.Weights.BandRegular
import RemovableSingularityLean.Weights.BandRetract
import RemovableSingularityLean.IntrinsicFlux.FluxBranchSmooth
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The two fields in the same weighted space

§7. A local retraction gives an ambient
extension of the corrected angular term and the last weight. Off
the domain of the latter the actual cutoff vanishes on a relative
neighborhood, so the weighted field extends continuously.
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
open Real

theorem radial_last_mem {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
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
    ContinuousOn f S → HasCompactSupport (S.domRestrict f) →
      MemLp (Y Γ) 2 ((μ).restrict S) ∧ MemLp (Y (radialX F S N e)) 2 ((μ).restrict S) := by
  intro f Γ Y hfc hk
  let g := radialG F N e
  have hg := radial_G_c1 hL hf hell hs hp.1 hc hn he hγ
  have hnorm (x) (hx : x ∈ S) : 0 < ‖x‖ := norm_pos_iff.mpr (hp.1 hx).2
  have hgrad : ContinuousOn (gapBaseGradient S g) S := by
    intro x hx
    obtain ⟨p,_,hc',hm,he',_⟩ := band_retract hs hx (hnorm x hx)
    have hG : ContDiffAt ℝ 1 (fun z => g (p z)) x :=
      ((hg _ hm.self_of_nhds).comp x hc'.contDiffWithinAt (mapsTo_preimage p S)).contDiffAt hm
    exact flux_branch_gradient_continuous hs hx hG (he'.mono fun _ h => congrArg g h.symm)
  have hX : ContinuousOn (radialX F S N e) S :=
    ((continuousOn_id.norm.inv₀ (fun x hx => (hnorm x hx).ne')).smul
      (continuousOn_id.sub ((hc.inner (𝕜 := ℝ) continuousOn_id).smul hc))).add
        (continuousOn_id.norm.smul hgrad)
  have hΓ := fun x (hx : x ∈ S) => radial_gamma F e W θ hs hc hn hx (hnorm x hx)
  refine ⟨radial_weighted_mem hL hf hell hs hp hc hn he hme (fun x hx => (hΓ x hx).1) hk ?_,
    radial_weighted_mem hL hf hell hs hp hc hn he hme (fun _ hx => radial_X_tangent F e hs hc hn hx)
      hk (hfc.smul hX)⟩
  intro x hx
  by_cases h : x ∈ D
  · obtain ⟨p,hpx,hc',hm,he',_⟩ := band_retract hs hx (hnorm x hx)
    have hpos : W (p x) ≠ 0 := by rw [hpx]; exact (hw x h).ne'
    have hW : ContDiffAt ℝ 1 (fun z => log (W (p z))) x :=
      (hreg p x hc' hm (by rwa [hpx])).log hpos
    have hu : ContinuousWithinAt (gapBaseGradient S (fun z => log (W z))) S x :=
      flux_branch_gradient_continuous hs hx hW
        (he'.mono fun _ h' => congrArg (fun z => log (W z)) h'.symm)
    apply (hfc x hx).smul
    refine ((continuousWithinAt_id.norm.smul hu).add ((continuousWithinAt_const (b := θ)).smul
      (continuousWithinAt_id.norm.smul (hgrad x hx)))).congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hΓ y hy).2
  refine (continuousWithinAt_const (b := (0 : E3))).congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [hz x hx h] with y hy
  simp [f,radialLastTest,hy]

end RemovableSingularityLean.StableRemoval
