/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxFlowRadial
import RemovableSingularityLean.IntrinsicFlux.FluxScalePatch
import RemovableSingularityLean.IntrinsicFlux.FluxPhase
import RemovableSingularityLean.OneSidedCurvature.HigherFrame
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Tactic.NormNum

/-!
# Uniform radial bounds on rescaled geodesic fans

§5. The original integrand controls the
vertical Hessian on the entire half ball. Its bound applies to each
rescaled fan, including the frozen integrand at scale zero.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Filter Topology Metric FiniteGenus
local notation "U" => ball (0 : E3) 1
local notation "Q" => ℝ × ℝ

theorem flux_scaled_flow_radial {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : E3} {r : ℝ}, ‖c‖ + |r| / 2 ≤ 1 / 2 →
      let G := fun y : E3 => F (c + r • y)
      ∀ {S : Set E3} {B : Q → E3 × E3} {I : Set ℝ} {t θ : ℝ},
      embedded_surface S → massStationary G S → MassFlowOn S B I → IsOpen I → t ∈ I →
      (B (t,θ)).1 ∈ closedBall (0 : E3) (1/2) →
      let a := fun q => fluxRadialA G S (B q).1 (B q).2
      l ≤ a (t,θ) ∧ a (t,θ) ≤ L ∧ ContDiffAt ℝ 1 a (t,θ) := by
  obtain ⟨L,hL,hsize,_⟩ := white_coefficient_bounds hf
  refine ⟨L,hL,?_⟩
  intro c r h G S B I t θ hs hstat hB hi ht hx a
  obtain ⟨hb',hh',hf',hell'⟩ := flux_scale_inputs hb hh hf hell h
  obtain ⟨_,_,hflow⟩ := flux_flow_radial hl hb' hh' hf' hell'
  obtain ⟨ha,_,hc⟩ := hflow hs hstat hB hi ht hx
  refine ⟨ha,?_,hc⟩
  let x := (B (t,θ)).1
  have hxU : x ∈ U := closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1) hx
  have hu := (hB t ht θ).1
  obtain ⟨g,hg⟩ := hs _ hu.1
  let n := gapLocalNormal g x
  have hn : ‖n‖ = 1 := (gap_local_normal_eventually hg).self_of_nhds.2.1
  have hm : ∀ᶠ u in 𝓝 t, (B (u,θ)).1 ∈ S :=
    (hi.eventually_mem ht).mono fun u hu => (hB u hu θ).1.1
  have ho := (flux_unit_normal hs hg hu hm).1
  obtain ⟨he,hperp⟩ := flux_oriented_frame hn hu.2.1 ho
  obtain ⟨hP,_⟩ := hsize (c + r • x,n)
    ⟨(flux_scale_patch h).2.1 hx,mem_closedBall_zero_iff.mpr (hn.le.trans (by norm_num)),hn.ge⟩
  obtain ⟨hp,hell''⟩ := higher_frame_elliptic
    (hf' x hxU n (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))) (hell' x hxU n hn) hP he hperp
  change fluxRadialA G S x (B (t,θ)).2 ≤ L
  rw [flux_radial_a_eq (F := G) hs hu.1 hg (hh' x hxU)]
  simpa [fluxRotD,frameQuadratic] using! (flux_phase_derivatives hl hp hell'' 0).2.2.2.2.1

end RemovableSingularityLean.IntrinsicFlux
