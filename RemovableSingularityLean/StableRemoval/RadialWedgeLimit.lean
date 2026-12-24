/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialWedgeJet
public import RemovableSingularityLean.StableRemoval.RadialLipDifferentiable
import RemovableSingularityLean.StableRemoval.FullTurnLimit
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stokes formula with a compact Lipschitz weight

§7. Approximate the scalar test on the surface, using
the same normal field and the same covector throughout. The factor
r² converts the two-form density to radial area.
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

theorem radial_wedge_lip {S : Set E3} {N e : E3 → E3} {H : E3 → Cov} {f : E3 → ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hc : ContinuousOn N S)
    (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y))
    (he : ∀ y ∈ S, ‖e y‖ = 1 ∧ ⟪N y,e y⟫ = 0)
    (hH : ContDiffOn ℝ 1 H S) (hl : ∃ K, LipschitzOnWith K f S)
    (hk : HasCompactSupport (S.domRestrict f)) :
    let Z := fun x => ‖x‖^2 * radialWedge S N e (fun y => f y^2 • H y) x
    IntegrableOn Z S μ ∧ (∫ x in S, Z x ∂μ) = 0 := by
  intro Z
  let J := radialWedgeJet S N e H
  let T := fun (u : E3 → ℝ) x => J (x,u x,gapBaseGradient S u x)
  have hm := measurableSet_gap_surface hs
  have h₀ : (0:E3) ∉ P₀ := fun h => h.2 rfl
  obtain ⟨v,hv,hlim⟩ := full_turn_lip_approx hs (isOpen_ball.sdiff isClosed_singleton)
    hp.1 h₀ hl hk
  obtain ⟨_,hi,ht⟩ := hlim J (radial_wedge_jet_continuous hs hc hn he hH) (by
    intro x _
    simp [J,radialWedgeJet])
  have hz (m) : (∫ x in S, T (v m) x ∂μ) = 0 := by
    obtain ⟨hu,hk',ht'⟩ := hv m
    let B := fun y => v m y^2 • H y
    have hB : ContDiffOn ℝ 1 B S := (hu.contDiffOn.pow 2).smul hH
    have hb (x) (hxS : x ∈ S) (hx : x ∉ S ∩ tsupport (v m)) : B x = 0 := by
      have hh : x ∉ tsupport (v m) := fun h => hx ⟨hxS,h⟩
      simp [B,image_eq_zero_of_notMem_tsupport hh]
    obtain ⟨_,hzero⟩ := radial_wedge_zero hs hc hn he hB (hp.isCompact_inter hk' ht')
      inter_subset_left hb
    have heq : EqOn (fun x => ‖x‖ ^ (-2 : ℝ) * T (v m) x) (radialWedge S N e B) S := by
      intro x hx
      have hne : x ≠ 0 := (hp.1 hx).2
      dsimp only [T,J]
      rw [radial_wedge_jet_eq hs hc hn he hH hx
        (hu.differentiable one_ne_zero x).differentiableWithinAt, Real.rpow_neg (norm_nonneg x),
        Real.rpow_two,inv_mul_cancel_left₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))]
    rw [(full_turn_radial_change hm (T (v m))).2,setIntegral_congr_fun hm heq]
    exact hzero
  have heq : T f =ᵐ[(μ).restrict S] Z := by
    filter_upwards [ae_restrict_mem hm,radial_lip_differentiable hs hc hn hl] with x hx hd
    exact radial_wedge_jet_eq hs hc hn he hH hx hd
  refine ⟨hi.congr heq,?_⟩
  rw [← integral_congr_ae heq]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr (fun m => (hz m).symm))

end RemovableSingularityLean.StableRemoval
