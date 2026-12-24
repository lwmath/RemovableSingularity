/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.WeightTilt
import RemovableSingularityLean.RemovalCriteria.ShiftedConvexity
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Height flux on the positive side of a graph

§4. The transpose of the anisotropic first variation
tensor acts on the reference gradient. The slab inequality gives
coercivity against the true tangential gradient of height.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry RemovalCriteria MeasureTheory
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal

open WithLp Matrix

/-- W at a point with frozen fibre G, graph gradient length r,
reference normal N and surface normal n. -/
@[expose] noncomputable def tubeFlux (G : E3 → ℝ) (r : ℝ) (N n : E3) : E3 :=
  (r / G N) • (G n • gradient G N - ⟪gradient G N,n⟫ • gradient G n)

private theorem tube_euler {G : E3 → ℝ} {n : E3}
    (hh : ∀ z (t : ℝ), G (t • z) = |t| * G z)
    (hc : ∀ z, z ≠ 0 → ContDiffAt ℝ 2 G z) (hn : ‖n‖ = 1) :
    ⟪gradient G n,n⟫ = G n := by
  rw [inner_gradient_left]
  have hd := ((hc n (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))).differentiableAt
    (by norm_num)).hasFDerivAt
  have h := hd.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_id' (1 : ℝ))
  rw [one_smul] at h
  apply h
  filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
  rw [hh,abs_of_pos ht,smul_eq_mul]

theorem tube_flux_coercive {G : E3 → ℝ} {l U : ℝ} (hl : 0 < l)
    (hh : ∀ z (t : ℝ), G (t • z) = |t| * G z)
    (hc : ∀ z, z ≠ 0 → ContDiffAt ℝ 2 G z)
    (hb : ∀ z, ‖z‖ = 1 → l ≤ G z ∧ G z ≤ U)
    (ht : ∀ z, ‖z‖ = 1 → ∀ v, ⟪z,v⟫ = 0 →
      l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) z v v)
    {S : Set E3} {g w : E3 → ℝ} {x e : E3}
    (hs : embedded_surface S) (hx : x ∈ S) (hg : defines_surface_at 2 g S x)
    (he : ‖e‖ = 1) (hd : DifferentiableAt ℝ (graphHeight e w) x) :
    let h := graphHeight e w
    let N := leafNormal h x
    let n := gapLocalNormal g x
    let W := tubeFlux G ‖gradient h x‖ N n
    let c := min ((l / 2) ^ 2 / 2) ((l / 2) / U) / U
    0 < c ∧ ⟪W,n⟫ = 0 ∧ c * tubeTilt S e w x ^ 2 ≤ ⟪W,gapBaseGradient S h x⟫ := by
  intro h N n W c
  obtain ⟨_,hn,_,ho⟩ := (gap_local_normal_eventually hg).self_of_nhds
  obtain ⟨_,_,_,hN,ha⟩ := graph_height_reference_normal he hd
  have hpos := hl.trans_le (hb N hN).1
  have hU := hpos.trans_le (hb N hN).2
  have hr : 1 ≤ ‖gradient h x‖ := by
    have H := abs_real_inner_le_norm (gradient h x) e
    rwa [inner_gradient_left,leaf_axial_derivative (graphHeight_translate he w) hd,
      abs_one,he,mul_one] at H
  have hz : ⟪W,n⟫ = 0 := by
    change ⟪tubeFlux G _ N n,n⟫ = _
    rw [tubeFlux,real_inner_smul_left,inner_sub_left,real_inner_smul_left,
      real_inner_smul_left,tube_euler hh hc hn]
    ring
  refine ⟨by unfold c; positivity,hz,?_⟩
  have hp : ⟪W,gapBaseGradient S h x⟫ =
      (‖gradient h x‖ ^ 2 / G N) * (G n * G N - fderiv ℝ G N n * fderiv ℝ G n N) := by
    rw [higher_gradient_local hs hx hg hd,inner_sub_right,real_inner_smul_right,
      show ⟪W,gapLocalNormal g x⟫ = 0 from hz,mul_zero,sub_zero]
    have hn' : ⟪W,N⟫ = (‖gradient h x‖ / G N) *
        (G n * G N - fderiv ℝ G N n * fderiv ℝ G n N) := by
      unfold W tubeFlux
      rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
        tube_euler hh hc hN,inner_gradient_left,inner_gradient_left]
    conv_lhs => rw [show gradient h x = ‖gradient h x‖ • N from ha,real_inner_smul_right,hn']
    ring
  have hslab := (slab_of_elliptic hl hh hc hb ht hn hN).1
  have htilt := (tubeTilt_eq_normal hs hx hg hn (fun v => (ho v).mp) hd).2
  rw [hp,htilt]
  unfold c
  rw [div_eq_inv_mul, mul_assoc]
  have hj : U⁻¹ ≤ ‖gradient h x‖ ^ 2 / G N := by
    rw [← one_div]
    exact (one_div_le_one_div_of_le hpos (hb N hN).2).trans
      (div_le_div_of_nonneg_right (one_le_pow₀ hr) hpos.le)
  exact mul_le_mul hj hslab (by positivity) (by positivity)

end RemovableSingularityLean.OneSidedCurvature
