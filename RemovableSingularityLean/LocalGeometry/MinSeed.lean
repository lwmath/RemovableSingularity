/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinSeedSpeed
import RemovableSingularityLean.LocalGeometry.GraphLocalFlow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Short rays joining a graph point to nearby points

§2. Fix a positive time in a local flow window around zero initial
velocity. On the stationary solution the Jacobi equation has vanishing
curvature coefficient. The position differential in the initial velocity
is therefore time times the identity. Inversion and rescaling give rays
of arbitrarily small length as the endpoint approaches the center.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set E} {u : E → ℝ} {x : E} {R t : ℝ}

/-- The vertical part of the initial variation gives the free Jacobi
field along the stationary solution. -/
private theorem graphVariation_fst_zero_velocity {z : ℝ → E × E}
    {P : ℝ → E →L[ℝ] E} {Z : ℝ → E × E →L[ℝ] E × E}
    (hz : ∀ s ∈ Icc (-R) R, (z s).2 = 0)
    (hp : IsGraphParallel u z P R) (hj : IsGraphJacobi u z P Z R)
    (ht : t ∈ Icc 0 R) (v : E) :
    (graphVariation u z P Z t (0, v)).1 = t • v := by
  have hI : Icc 0 R ⊆ Icc (-R) R :=
    Icc_subset_Icc (neg_nonpos.mpr (ht.1.trans ht.2)) le_rfl
  have hG (s : ℝ) (hs : s ∈ Icc 0 R) (w : E) : graphGamma u (z s) w = 0 := by
    simp only [graphGamma, graphConnection, hz s (hI hs), map_zero,
      ContinuousLinearMap.smulRight_apply, zero_apply, zero_smul]
  have hK (s : ℝ) (hs : s ∈ Icc 0 R) (w : E) :
      graphCurvatureMatrix u (z s) (P s) w = 0 := by
    simp only [graphCurvatureMatrix, hz s (hI hs), map_zero]
    rw [surfaceJacobiOperator_transverse _ (inner_zero_left _)]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_smul]
  let X := fun s => P s (Z s (0, v)).1
  let Y := fun s => P s (Z s (0, v)).2
  have hX0 : X 0 = 0 := by
    simp only [X, hj.1, graphToFrame, graphFrameIn_apply, map_zero]
  have hY0 : Y 0 = v := by
    simp only [Y, hj.1, graphToFrame, graphFrameIn_apply, map_zero, add_zero, hp.1,
      graphFrameInv_right (graphMetric_graphBasis _)]
  have hY (s : ℝ) (hs : s ∈ Icc 0 R) : HasDerivAt Y 0 s := by
    refine ((hp.2 s (hI hs)).clm_apply (hj.2.2 (0, v) s (hI hs))).congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, neg_apply, hG s hs, hK s hs, neg_zero,
      map_zero, add_zero]
  have hYv (s : ℝ) (hs : s ∈ Icc 0 R) : Y s = v :=
    (constant_of_has_deriv_right_zero (f := Y)
      (fun r hr => (hY r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hY r (Ico_subset_Icc_self hr)).hasDerivWithinAt) s hs).trans hY0
  have hX (s : ℝ) (hs : s ∈ Icc 0 R) : HasDerivAt X v s := by
    refine ((hp.2 s (hI hs)).clm_apply (hj.2.1 (0, v) s (hI hs))).congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, neg_apply, hG s hs, neg_zero, zero_add]
    exact hYv s hs
  have hlin (s : ℝ) : HasDerivAt (fun r : ℝ => r • v) v s := by
    simpa only [one_smul] using (hasDerivAt_id' s).smul_const v
  exact eq_of_has_deriv_right_eq (f := X) (g := fun r => r • v) (f' := fun _ => v)
    (fun s hs => (hX s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s _ => (hlin s).hasDerivWithinAt)
    (fun s hs => (hX s hs).continuousAt.continuousWithinAt)
    (fun s _ => (hlin s).continuousAt.continuousWithinAt)
    (hX0.trans (zero_smul ℝ v).symm) t ht

/-- For any fixed positive time in the flow window, the positions reached
from small initial velocities cover a neighborhood of the center. -/
private theorem map_nhds_graph_endpoint {Ψ : ℝ → E × E → E × E}
    {P : ℝ → E →L[ℝ] E} {Z : ℝ → E × E →L[ℝ] E × E}
    (hz : ∀ s ∈ Icc (-R) R, Ψ s (x, 0) = (x, 0))
    (hp : IsGraphParallel u (fun s => Ψ s (x, 0)) P R)
    (hj : IsGraphJacobi u (fun s => Ψ s (x, 0)) P Z R)
    (ht : 0 < t) (htR : t < R)
    (hF : ContDiffAt ℝ 1 (Function.uncurry Ψ) (t, x, 0))
    (hD : HasFDerivAt (Ψ t) (graphVariation u (fun s => Ψ s (x, 0)) P Z t) (x, 0)) :
    map (fun v => (Ψ t (x, v)).1) (𝓝 0) = 𝓝 x := by
  let F := fun v => (Ψ t (x, v)).1
  have hc : ContDiffAt ℝ 1 F 0 := by
    have hi : ContDiffAt ℝ 1 (fun v : E => (t, x, v)) 0 :=
      contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)
    exact (hF.comp 0 hi).fst
  have hd := (hD.comp (0 : E) ((hasFDerivAt_const (𝕜 := ℝ) x 0).prodMk
    (hasFDerivAt_id 0))).fst
  have hs := hc.hasStrictFDerivAt hd one_ne_zero
  have h0 : F 0 = x :=
    congrArg Prod.fst (hz t ⟨(neg_nonpos.mpr (ht.trans htR).le).trans ht.le, htR.le⟩)
  have he : map F (𝓝 0) = 𝓝 (F 0) := by
    refine hs.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr fun w => ⟨t⁻¹ • w, ?_⟩)
    exact (graphVariation_fst_zero_velocity
      (fun s h => congrArg Prod.snd (hz s h)) hp hj ⟨ht.le, htR.le⟩ _).trans
      (smul_inv_smul₀ ht.ne' w)
  rwa [h0] at he

/-- All sufficiently close, distinct endpoints can be reached by a unit
graph geodesic of length less than any prescribed positive tolerance. -/
theorem exists_short_unit_ray (hd : Module.finrank ℝ E = 2)
    (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hx : x ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, y ≠ x → ∃ (T : ℝ) (z : ℝ → E × E),
      0 < T ∧ T < ε ∧ (z 0).1 = x ∧ (z T).1 = y ∧
      IsIntegralCurveOn z (fun _ => graphSpray u) (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, (z t).1 ∈ U) ∧
      ∀ t ∈ Icc 0 T, graphMetric (fderiv ℝ u (z t).1) (z t).2 (z t).2 = 1 := by
  have hm : MapsTo Prod.fst {(x, (0 : E))} U := by
    rintro _ rfl
    exact hx
  obtain ⟨W, B, R, Ψ, hW, hsub, hWB, _, hBU, hR, h0, hz, hB, huniq, hF, hex, hD⟩ :=
    exists_local_graph_flow hd ho hu isCompact_singleton hm
  have hxW := singleton_subset_iff.mp hsub
  have hstat : IsIntegralCurveOn (fun _ => (x, (0 : E))) (fun _ => graphSpray u)
      (Icc (-R) R) := by
    intro s _
    refine (hasDerivAt_const s (x, (0 : E))).hasDerivWithinAt.congr_deriv ?_
    simp only [graphSpray, map_zero, neg_zero, Prod.mk_zero_zero]
  have hcenter : ∀ s ∈ Icc (-R) R, Ψ s (x, 0) = (x, 0) :=
    fun _ hs => huniq _ _ (hz _ hxW) (hB _ hxW) hstat (fun _ _ => hWB hxW) (h0 _ hxW) hs
  obtain ⟨P, Z, hp, hj⟩ := hex _ hxW
  obtain ⟨t, ht, htR⟩ := exists_between hR
  have hti : t ∈ Ioo (-R) R := ⟨(neg_lt_zero.mpr hR).trans ht, htR⟩
  have hmap := map_nhds_graph_endpoint hcenter hp hj ht htR
    (hF.contDiffAt ((isOpen_Ioo.prod hW).mem_nhds ⟨hti, hxW⟩)) (hD _ hxW P Z hp hj t hti)
  let p := fderiv ℝ u x
  let c := fun v => Real.sqrt (graphMetric p v v)
  have hsmall : ∀ᶠ v in 𝓝 (0 : E), t * c v < ε := by
    have hc : Continuous c :=
      ((graphMetricForm p).continuous.clm_apply continuous_id).sqrt
    exact (continuous_const.mul hc).continuousAt.eventually_lt continuousAt_const
      (by simpa only [Pi.mul_apply, c, graphMetric, inner_zero_left, map_zero, zero_mul, zero_add,
        Real.sqrt_zero, mul_zero] using hε)
  have hmem : ∀ᶠ v in 𝓝 (0 : E), (x, v) ∈ W :=
    (continuousAt_const.prodMk continuousAt_id).eventually (hW.eventually_mem hxW)
  rw [← hmap, eventually_map]
  filter_upwards [hmem, hsmall] with v hv hlen
  intro hne
  have hv0 : v ≠ 0 := fun h =>
    hne (h.symm ▸ congrArg Prod.fst (hcenter t (Ioo_subset_Icc_self hti)))
  have hpos : 0 < graphMetric p v v := by
    rw [graphMetric, real_inner_self_eq_norm_sq]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hv0)) (mul_self_nonneg _)
  have hc : 0 < c v := Real.sqrt_pos_of_pos hpos
  have hI : Icc 0 t ⊆ Icc (-R) R := Icc_subset_Icc (neg_nonpos.mpr hR.le) htR.le
  have hspeed : graphMetric (fderiv ℝ u (Ψ 0 (x, v)).1) (Ψ 0 (x, v)).2
      (Ψ 0 (x, v)).2 = c v ^ 2 := by
    rw [h0 _ hv]
    exact (Real.sq_sqrt hpos.le).symm
  obtain ⟨w, hw0, hwt, hw, hwU, hw1⟩ := exists_unit_ray_of_graphSpray ho hu
    ((hz _ hv).mono hI) (fun _ hs => hBU (hB _ hv (hI hs))) hc hspeed
  rw [sub_zero] at hwt hw hwU hw1
  exact ⟨_, w, mul_pos ht hc, hlen, hw0.trans (congrArg Prod.fst (h0 _ hv)), hwt, hw, hwU, hw1⟩

end RemovableSingularityLean.LocalGeometry
