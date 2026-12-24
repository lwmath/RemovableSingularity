/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxStarLocal
public import RemovableSingularityLean.IntrinsicFlux.FluxWeightPatch
import RemovableSingularityLean.IntrinsicFlux.FluxWeightCover
import RemovableSingularityLean.LocalGeometry.SVArea
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Ring

/-!
# Moving curvature energy controlled by ordinary energy

§5. Choose a universal upper limit for the moving
scale. The comparison constant precedes the translation, dilation,
surface, selection, scale and test. Outside the support only the
common gradient term can contribute.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open scoped ENNReal NNReal RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3
local notation "D" => intrinsicEDist

local notation "ω" => surfaceMeasure Plane (ball 0 1)
local notation "U" => ball (0 : E3) 1
attribute [local instance] sv_plane_haar

theorem flux_star_comparison {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {S V K P : Set E3} {H d k : ℝ}
      {A : E3 → ℝ × ℝ → E3 × E3} {T : E3 → ℝ → ℝ},
    embedded_surface S → FluxPatchStationary F S → K ⊆ ball (0:E3) (1/4) →
    d ≤ 1 / 8 → FluxTurnSelection S V K H d k P A T →
    ∀ u ∈ Ioc (0:ℝ) (1/1048576), ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
    (∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) →
    let s := fluxRadius S P d k
    (∫⁻ y in S, fluxStarEnergy S s f u y ∂μ) ≤ C * ∫⁻ y in S, fluxEnergy S f y ∂μ := by
  obtain ⟨B,hB,hpeak⟩ := flux_star_local hl hb hh hf hell
  obtain ⟨N,hcover⟩ := flux_weight_cover
  let L := (16 + E (4 * 16^2 / B) * ω) * (1 + E (256 * 16^2))
  refine ⟨L * N + 1,?_,?_⟩
  · have hω : ω < ⊤ := measure_ball_lt_top
    unfold L
    finiteness
  intro S V K P H d k A T hs hstat hK hd hsel u hu f htest hm s
  have hc := hsel
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hc
  obtain ⟨_,_,⟨L₀,hL⟩,_,hcomp,hJ,hsub,hmeas,_⟩ := ht htest hm
  let J := closure {x ∈ S | f x ≠ 0}
  let Z := fluxStarEnergy S s f u
  let W := fluxEnergy S f
  have hj : (∫⁻ y in J, Z y ∂μ) ≤ L * (N * ∫⁻ y in S, W y ∂μ) :=
    hcover hs hsel hcomp hsub hmeas fun p hp => flux_weight_patch hs hsel hu hB
      (fun x hx b hb' hu' => hpeak hs hstat hK hd hsel x hx b hb' u hu') hsub hL hmeas hp
  have hout : (∫⁻ y in S \ J, Z y ∂μ) ≤ ∫⁻ y in S, W y ∂μ := by
    refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono (show S \ J ⊆ S from sdiff_subset) le_rfl) (le_refl W))
    refine setLIntegral_mono' ((measurableSet_gap_surface hs).diff hJ) ?_
    intro x hx
    have hz : f x = 0 := by
      by_contra hn
      exact hx.2 (subset_closure ⟨hx.1,hn⟩)
    simp [W,Z,fluxEnergy,fluxStarEnergy,hz]
  have hjs : S ∩ J = J := inter_eq_self_of_subset_right (hsub.trans inter_subset_left)
  rw [← lintegral_inter_add_sdiff _ _ hJ,hjs,add_mul,one_mul,mul_assoc]
  exact add_le_add hj hout

end RemovableSingularityLean.IntrinsicFlux
