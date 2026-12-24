/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxGeodesicDerivative
public import RemovableSingularityLean.OneSidedCurvature.MassFlowFamily
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Joint regularity on the geodesic fan

The bounds for the radial coefficient are uniform in the fan and
the surface. In time and initial angle it is jointly C¹, including
at the centre whenever the flow extends to negative time.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Filter Topology Metric FiniteGenus
local notation "U" => ball (0 : E3) 1
local notation "Q" => ℝ × ℝ

theorem flux_flow_radial {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {S : Set E3} {B : Q → E3 × E3} {I : Set ℝ} {t θ : ℝ},
      embedded_surface S → massStationary F S → MassFlowOn S B I → IsOpen I → t ∈ I →
      (B (t,θ)).1 ∈ closedBall (0 : E3) (1/2) →
      let a := fun q => fluxRadialA F S (B q).1 (B q).2
      l ≤ a (t,θ) ∧ a (t,θ) ≤ L ∧ ContDiffAt ℝ 1 a (t,θ) := by
  obtain ⟨L,hL,hframe⟩ := flux_frame_stationary hl hb hh hf hell
  refine ⟨L,hL,?_⟩
  intro S B I t θ hs hstat hB hi ht hx a
  obtain ⟨hu,hc⟩ := hB t ht θ
  obtain ⟨g,hg⟩ := hs _ hu.1
  let X := fun q => (B q).1
  let N := gapLocalNormal g ∘ X
  let E := fun q => fluxOrientedFrame (N q) (B q).2
  let P := fun q => frameHessian (F (X q)) (N q) (E q)
  have hxU : X (t,θ) ∈ U := closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1) hx
  obtain ⟨hn,hn1,_⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have hm : ∀ᶠ r in 𝓝 t, X (r,θ) ∈ S :=
    (hi.eventually_mem ht).mono fun r hr => (hB r hr θ).1.1
  have ho := (flux_unit_normal hs hg hu hm).1
  obtain ⟨he,hperp⟩ := flux_oriented_frame hn1 hu.2.1 ho
  obtain ⟨_,hell',_,_,_,_,hrot,_⟩ := hframe hs hstat hu.1 hx hg he hperp
  have ha : a (t,θ) = (P (t,θ)).det / P (t,θ) 1 1 :=
    flux_radial_a_eq hs hu.1 hg (hh _ hxU) _
  have hbds : l ≤ a (t,θ) ∧ a (t,θ) ≤ L := by
    rw [ha]
    simpa only [Real.cos_zero, Real.sin_zero, neg_zero, zero_smul, one_smul, zero_add]
      using! And.intro (hrot 0).1 (hrot 0).2.1
  refine ⟨hbds.1,hbds.2,?_⟩
  have hd : l ≤ P (t,θ) 1 1 := by simpa [frameQuadratic] using! (hell' 0 1).1
  have hN : ContDiffAt ℝ 1 N (t,θ) := hn.comp (f := X) (t,θ) hc.fst
  have hE (i) : ContDiffAt ℝ 1 (fun q => E q i) (t,θ) := by
    fin_cases i
    · exact hc.snd
    exact (tubeCrossL.contDiff.contDiffAt.comp _ hN).clm_apply hc.snd
  have hF := hf _ hxU _ (norm_ne_zero_iff.mp (hn1.trans_ne one_ne_zero))
  have hC := (white_coefficients_smooth hF).fst.comp (t,θ) (hc.fst.prodMk hN)
  have hP (i j) : ContDiffAt ℝ 1 (fun q => P q i j) (t,θ) :=
    (hC.clm_apply (hE i)).clm_apply (hE j)
  have hdet : ContDiffAt ℝ 1 (fun q => (P q).det) (t,θ) := by
    simp_rw [Matrix.det_fin_two]
    exact ((hP 0 0).mul (hP 1 1)).sub ((hP 0 1).mul (hP 1 0))
  refine (hdet.div (hP 1 1) (hl.trans_le hd).ne').congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually (hi.eventually_mem ht),
    hc.fst.continuousAt.eventually (gap_local_normal_eventually hg),
    hc.fst.continuousAt.eventually (isOpen_ball.eventually_mem hxU)] with q hq hqg hqU
  exact flux_radial_a_eq hs (hB q.1 hq q.2).1.1 hqg.2.2.1 (hh _ hqU) _

end RemovableSingularityLean.IntrinsicFlux
