/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.Radius
import RemovableSingularityLean.FiniteGenus.NormalCharts
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Local control of intrinsic cutoffs

§4. A normal chart has isometric differential at the center.
On a smaller disk its secants differ from those of this isometry
by at most half the parameter distance. Lift straight segments in
that disk to compare the two distances and estimate the tangential
gradient of a cutoff.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry FiniteGenus
open scoped ENNReal NNReal RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

private theorem tube_cut_chart {S : Set E3} {x n : E3} {φ : Plane → E3}
    (hφ : normal_chart S x n φ) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ ball (0 : Plane) r, ∀ b ∈ ball (0 : Plane) r,
      intrinsicEDist S (φ a) (φ b) ≤ ENNReal.ofReal (2 * dist a b) ∧
        dist a b ≤ 2 * dist (φ a) (φ b) := by
  obtain ⟨_,_,hc,hm,_,⟨i,hi,_⟩,_⟩ := hφ
  have hd := hc.hasStrictFDerivAt (hc.differentiableAt (by decide)).hasFDerivAt (by decide)
  obtain ⟨V,hV,hv⟩ := hd.approximates_deriv_on_nhds
    (c := (1 / 2 : ℝ≥0)) (Or.inr (by norm_num))
  have hU : V ∩ φ ⁻¹' S ∈ 𝓝 (0 : Plane) := inter_mem hV hm
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hU
  have hsec (a) (ha : a ∈ ball (0 : Plane) r) (b) (hb : b ∈ ball (0 : Plane) r) :
      |dist (φ a) (φ b) - dist a b| ≤ 1 / 2 * dist a b := by
    have h := (abs_norm_sub_norm_le _ _).trans (hv a (hsub ha).1 b (hsub hb).1)
    rw [hi, i.norm_map] at h
    simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using h
  have hl : LipschitzOnWith 2 φ (ball (0 : Plane) r) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    rw [NNReal.coe_ofNat]
    linarith only [(abs_le.mp (hsec a ha b hb)).2, dist_nonneg (x := a) (y := b)]
  refine ⟨r,hr,?_⟩
  intro a ha b hb
  refine ⟨?_,by linarith only [(abs_le.mp (hsec a ha b hb)).1]⟩
  have hline := (convex_ball (0 : Plane) r).mapsTo_lineMap ha hb
  have hmap : MapsTo φ (ball (0 : Plane) r) S := fun _ hz => (hsub hz).2
  have hlip := hl.comp (lipschitzWith_lineMap (𝕜 := ℝ) a b).lipschitzOnWith hline
  simpa only [Function.comp_apply,AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one,
    NNReal.coe_mul,NNReal.coe_ofNat,coe_nndist,mul_one] using
    intrinsicEDist_le_of_lipschitzOnWith zero_le_one (hmap.comp hline) hlip

/-- On a relative neighborhood the intrinsic distance is at most
four times the ambient distance. -/
theorem tube_cut_local {S : Set E3} {x : E3} (hs : embedded_surface S) (hx : x ∈ S) :
    ∃ W ∈ 𝓝[S] x, ∀ y ∈ W, ∀ z ∈ W,
      intrinsicEDist S y z ≤ ENNReal.ofReal (4 * dist y z) := by
  obtain ⟨n,φ,hφ⟩ := exists_normal_chart hs hx
  obtain ⟨r,hr,hcmp⟩ := tube_cut_chart hφ
  obtain ⟨Q,_,he⟩ := hφ.2.2.2.2.1
  have hQ : Tendsto (fun y => Q (y - x)) (𝓝 x) (𝓝 0) := by
    have h : Continuous (fun y => Q (y - x)) :=
      Q.continuous.comp (continuous_id.sub continuous_const)
    simpa only [sub_self,map_zero] using h.tendsto x
  have hq : ∀ᶠ y in 𝓝 x, Q (y - x) ∈ ball 0 r := hQ (ball_mem_nhds 0 hr)
  refine ⟨φ '' ball (0 : Plane) r,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds,
      hq.filter_mono nhdsWithin_le_nhds] with y hy hy' hyQ
    exact ⟨_,hyQ,hy' hy⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  obtain ⟨hip,hba⟩ := hcmp a ha b hb
  exact hip.trans (ENNReal.ofReal_le_ofReal (by linarith only [hba]))

private theorem tube_cut_chart_bound {S : Set E3} {x n : E3} {φ : Plane → E3}
    {u : E3 → ℝ} {C : ℝ} (hφ : normal_chart S x n φ) (hc : 0 ≤ C)
    (h : ∀ᶠ y in 𝓝[S] x, edist (u y) (u x) ≤ ENNReal.ofReal C * intrinsicEDist S x y)
    (hd : DifferentiableWithinAt ℝ u S x) :
    ‖(fderivWithin ℝ u S x).comp (D φ 0)‖ ≤ 4 * C := by
  obtain ⟨r,hr,hcmp⟩ := tube_cut_chart hφ
  obtain ⟨_,h₀,hcφ,hm,_⟩ := hφ
  have ht : Tendsto φ (𝓝 0) (𝓝[S] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [h₀] using hcφ.continuousAt.tendsto,hm⟩
  have hu := hd.hasFDerivWithinAt.comp_hasFDerivAt_of_eq 0
    (hcφ.differentiableAt (by decide)).hasFDerivAt hm h₀.symm
  apply hu.le_of_lip' (mul_nonneg (by norm_num) hc)
  filter_upwards [ht.eventually h, ball_mem_nhds (0 : Plane) hr] with a ha har
  have hi := (hcmp 0 (mem_ball_self hr) a har).1
  rw [h₀,dist_comm] at hi
  have hb := ha.trans (mul_le_mul_right hi (ENNReal.ofReal C))
  rw [edist_dist, ← ENNReal.ofReal_mul hc, ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hc (mul_nonneg zero_le_two dist_nonneg))] at hb
  rw [Function.comp_apply,Function.comp_apply,h₀,← dist_eq_norm,← dist_eq_norm]
  exact hb.trans (by linarith only [mul_nonneg hc (dist_nonneg (x := a) (y := 0))])

/-- An intrinsic pointwise Lipschitz bound controls the tangential
gradient. At a point without a relative derivative the latter is zero. -/
theorem tube_cut_gradient {S : Set E3} {x : E3} {u : E3 → ℝ} {C : ℝ}
    (hs : embedded_surface S) (hx : x ∈ S) (hc : 0 ≤ C)
    (h : ∀ᶠ y in 𝓝[S] x, edist (u y) (u x) ≤ ENNReal.ofReal C * intrinsicEDist S x y) :
    ‖gapBaseGradient S u x‖ ≤ 4 * C := by
  have hf := (hs x hx).choose_spec
  obtain ⟨_,hn,_,hker⟩ := (gap_local_normal_eventually hf).self_of_nhds
  obtain ⟨φ,hφ⟩ := normal_chart_of_equation hx hf hn hker
  rw [gapBaseGradient,gapBaseNormal,dite_eq_left (hs x hx),
    NormedSpace.normalize_eq_self_of_norm_eq_one hn]
  have hC : 0 ≤ 4 * C := mul_nonneg (by norm_num) hc
  by_cases hd : DifferentiableWithinAt ℝ u S x
  · let n := gapLocalNormal (hs x hx).choose x
    let v := gapTangentialGradient S n u x
    have hv : ⟪n,v⟫ = 0 := by
      rw [show v = gradientWithin u S x - ⟪n,gradientWithin u S x⟫ • n from rfl,
        inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
        show ‖n‖ = 1 from hn,one_pow,mul_one,sub_self]
    have hsq : ‖v‖ ^ 2 = fderivWithin ℝ u S x v := by
      rw [← real_inner_self_eq_norm_sq]
      change ⟪gradientWithin u S x - ⟪n,gradientWithin u S x⟫ • n,v⟫ = _
      rw [inner_sub_left,real_inner_smul_left,hv,mul_zero,sub_zero,inner_gradientWithin_left]
    obtain ⟨i,hi,he⟩ := hφ.2.2.2.2.2.1
    obtain ⟨a,ha⟩ := (he v).mp hv
    have hb := ((fderivWithin ℝ u S x).comp (D φ 0)).le_of_opNorm_le
      (tube_cut_chart_bound hφ hc h hd) a
    rw [ContinuousLinearMap.comp_apply,hi,ha,← hsq,Real.norm_of_nonneg (sq_nonneg _),
      ← i.norm_map a,ha] at hb
    change ‖v‖ ≤ _
    rcases (norm_nonneg v).eq_or_lt with hz | hp
    · exact hz.ge.trans hC
    apply (mul_le_mul_iff_left₀ hp).mp
    rwa [← sq]
  simpa only [gapTangentialGradient,gradientWithin,
    fderivWithin_zero_of_not_differentiableWithinAt hd, map_zero, inner_zero_right,
    zero_smul, sub_zero, norm_zero] using hC

end RemovableSingularityLean.OneSidedCurvature
