/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.Radius
import RemovableSingularityLean.LocalGeometry.GraphUniqueness
import RemovableSingularityLean.LocalGeometry.MinSeedSpeed
import RemovableSingularityLean.LocalGeometry.MinSurfaceLocal
import RemovableSingularityLean.LocalGeometry.TangentUniform
import Mathlib.Tactic.Linarith

/-!
# Uniqueness of short minimizing paths

§5. Lift the given paths into the same tangent disk and scale
their time intervals to the unit interval. The tangent exponential is
injective on the corresponding velocity disk. This proves equality of
the original paths without assuming that either path is smooth.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric LocalGeometry OneSidedCurvature
open scoped ENNReal RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "I" => Icc (0 : ℝ) 1
local notation "E" => ENNReal.ofReal

private theorem flux_minimizer_lift {S : Set E3} {p n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {r H T : ℝ} {z : Plane → ℝ → Plane × Plane} {γ : ℝ → E3}
    (hdisk : IsTangentGraphDisk S p i n u r H)
    (hz : ∀ v ∈ ball 0 r, z v 0 = (0, v) ∧ IsIntegralCurveOn (z v) (fun _ => graphSpray u) I ∧
      ∀ s ∈ I, (z v s).1 ∈ ball 0 r)
    (ht : 0 < T) (hlt : T < r) (h0 : γ 0 = p) (hm : MapsTo γ (Icc 0 T) S)
    (hl : LipschitzOnWith 1 γ (Icc 0 T)) (he : intrinsicEDist S p (γ T) = E T) :
    ∃ v ∈ ball 0 r, ∀ t ∈ I, tangentGraph p i n u (z v t).1 = γ (t * T) := by
  obtain ⟨hn, hi, hu0, _, hu, _, _, P, hP, _, hG, hshort⟩ := hdisk
  let X := tangentGraph p i n u
  have hg : IsMetricGraph u (ball 0 r) X S :=
    isMetricGraph_of_frame isOpen_ball hu hn hi (o := p) (fun a ha => (hG a ha).1)
  have hc : X 0 = p := by simp only [X, tangentGraph, hu0, map_zero, zero_smul, add_zero]
  obtain ⟨ρ, hTρ, hρ⟩ := exists_between hlt
  have hinside (q) (hq : q ∈ S) (hd : intrinsicEDist S (γ 0) q ≤ E ρ) :
      q ∈ X '' closedBall 0 ρ := by
    rw [h0] at hd
    have hq' := hshort _ hq (hd.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (ht.trans hlt)).mpr hρ))
    refine ⟨P q - P p, ?_, hq'.2⟩
    have hdist := (edist_le_intrinsicEDist _ _ _).trans hd
    rw [edist_dist, dist_comm p q, dist_eq_norm, ENNReal.ofReal_le_ofReal_iff (ht.trans hTρ).le]
      at hdist
    rw [mem_closedBall, dist_zero_right, ← map_sub]
    exact ((P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hP)).trans hdist
  obtain ⟨_, _, y, hy, hxy⟩ := lift_minimizing_path hg (isCompact_closedBall _ _)
    (closedBall_subset_ball hρ) hinside ht hTρ hm hl (by rwa [h0])
  have hy0 : (y 0).1 = 0 := hg.injOn (hy.2.2.2.1 0 (left_mem_Icc.mpr ht.le))
    (mem_ball_self (ht.trans hlt)) ((hxy _ (left_mem_Icc.mpr ht.le)).trans (h0.trans hc.symm))
  let v := T • (y 0).2
  have hv : v ∈ ball 0 r := by
    have hs := hy.2.2.2.2 0 (left_mem_Icc.mpr ht.le)
    rw [graphMetric, real_inner_self_eq_norm_sq] at hs
    have hv' := (sq_le_one_iff₀ (norm_nonneg _)).mp
      ((le_add_of_nonneg_right (mul_self_nonneg _)).trans_eq hs)
    rw [mem_ball_zero_iff, show v = T • (y 0).2 from rfl, norm_smul, Real.norm_of_nonneg ht.le]
    exact (mul_le_of_le_one_right ht.le hv').trans_lt hlt
  have hmap : MapsTo (fun s => s * T) I (Icc 0 T) :=
    fun _ hs => ⟨mul_nonneg hs.1 ht.le, mul_le_of_le_one_left ht.le hs.2⟩
  have hcurve := graphSpray_affine hy.2.2.1 hmap
    (fun _ _ => (hasDerivAt_mul_const T).hasDerivWithinAt)
  have hmatch := eqOn_graph_integralCurve (by simp) isOpen_ball hu (convex_Icc 0 1)
    (hz _ hv).2.1 hcurve (hz _ hv).2.2 (fun _ hs => hy.2.2.2.1 _ (hmap hs))
    (left_mem_Icc.mpr zero_le_one) (by rw [(hz _ hv).1, zero_mul, hy0])
  refine ⟨v, hv, fun t ht' => ?_⟩
  exact (congrArg (fun w : Plane × Plane => X w.1) (hmatch ht')).trans (hxy _ (hmap ht'))

theorem flux_injective {S K : Set E3} {p : E3} {d T : ℝ}
    (hs : embedded_surface S) (hp : p ∈ S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hd : 0 < d) (hd' : d ≤ 1 / 8)
    (hm : ∀ x ∈ S, intrinsicEDist S p x ≤ E d → x ∈ K)
    (ht : 0 ≤ T) (ht' : T < cappedRadius S d p / 512) {γ β : ℝ → E3}
    (hγ₀ : γ 0 = p) (hβ₀ : β 0 = p) (hT : γ T = β T)
    (hγ : MapsTo γ (Icc 0 T) S) (hβ : MapsTo β (Icc 0 T) S)
    (hlγ : LipschitzOnWith 1 γ (Icc 0 T)) (hlβ : LipschitzOnWith 1 β (Icc 0 T))
    (he : intrinsicEDist S p (γ T) = E T) :
    EqOn γ β (Icc 0 T) := by
  rcases ht.eq_or_lt with hzero | hpos
  · subst T
    intro t ht
    rw [le_antisymm ht.2 ht.1, hγ₀, hβ₀]
  let L := cappedRadius S d p / 2
  have hr := cappedRadius_pos hs hd hp
  have hL : 0 < L := half_pos hr
  have hLd : L ≤ d := (half_le_self hr.le).trans (cappedRadius_le_cap hd.le S p)
  have hi (x) (hx : x ∈ S) (h : intrinsicEDist S p x < E L) : x ∈ K :=
    hm x hx (h.le.trans (ENNReal.ofReal_le_ofReal hLd))
  have ha (x) (hx : x ∈ S) (h : intrinsicEDist S p x < E L) :
      L * gapBaseCurvature S x ≤ 1 := by
    have hc := gapBaseCurvature_le_of_intrinsicEDist_le_half hs hd hp hx h.le
    unfold L
    linarith only [(le_div_iff₀ hr).mp hc]
  obtain ⟨_, i, u, z, hdisk, _, hz, _, _, _, hinj, _⟩ :=
    exists_uniform_tangent_graph_exp hs hp hK hKS hL (by linarith only [hLd, hd']) zero_le_one hi ha
  have hlt : T < tangentFraction 1 * L := by
    unfold L tangentFraction
    linarith only [ht']
  obtain ⟨v, hv, hv'⟩ := flux_minimizer_lift hdisk hz hpos hlt hγ₀ hγ hlγ he
  obtain ⟨w, hw, hw'⟩ := flux_minimizer_lift hdisk hz hpos hlt hβ₀ hβ hlβ (by rwa [← hT])
  have hvw : v = w := by
    have h1 : (1 : ℝ) ∈ I := right_mem_Icc.mpr zero_le_one
    refine hinj hv hw ((hv' 1 h1).trans (Eq.trans ?_ (hw' 1 h1).symm))
    rwa [one_mul]
  subst w
  intro t ht
  have htime : t / T ∈ I :=
    ⟨div_nonneg ht.1 hpos.le, (div_le_one hpos).mpr ht.2⟩
  simpa only [div_mul_cancel₀ _ hpos.ne'] using (hv' _ htime).symm.trans (hw' _ htime)

end RemovableSingularityLean.IntrinsicFlux
