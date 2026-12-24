/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCancelLimit
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.OneSidedCurvature.HigherLipApprox
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-!
# The annular Jacobian identity with a Lipschitz coefficient

§7. The test coefficient includes the square of the radius
and the cutoff. The two products with the other field component
and its derivative are integrable by the same L² bounds.
-/

public section

namespace RemovableSingularityLean.Weights

open Set MeasureTheory OneSidedCurvature LocalGeometry RemovalCriteria IntrinsicFlux
open Filter Topology
open scoped ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3

private theorem band_moment_pair_limit {N v w : E3} {u : ℝ} {a : ℕ → ℝ} {b : ℕ → E3}
    {r : ℝ} {z : E3} (h : Tendsto (fun n => (a n,b n)) atTop (𝓝 (r,z))) :
    Tendsto (fun n => bandCurlPair N v (u • b n + a n • w)) atTop
      (𝓝 (bandCurlPair N v (u • z + r • w))) := by
  have ha : Tendsto a atTop (𝓝 r) := h.fst_nhds
  have hb : Tendsto b atTop (𝓝 z) := h.snd_nhds
  exact ((bandCurlPair N v).continuous.tendsto _).comp
    ((tendsto_const_nhds.smul hb).add (ha.smul tendsto_const_nhds))

theorem band_moment_cancel_lip {S O : Set E3} {N : E3 → E3}
    {v w : E3 → E3} {a u : E3 → ℝ}
    (hs : embedded_surface S) (ho : IsOpen O) (hp : proper_in S O)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hl : ∃ L, LipschitzOnWith L a S) (hk : HasCompactSupport (S.domRestrict a))
    (hu : MemLp u 2 ((μ).restrict S)) (hv : MemLp v 2 ((μ).restrict S))
    (hw : MemLp w 2 ((μ).restrict S))
    (h : ∀ b : E3 → ℝ, ContDiff ℝ 1 b → IsCompact (S ∩ tsupport b) →
      let f := fun x => bandCurlPair (N x) (v x) (u x • gradient b x + b x • w x)
      IntegrableOn f S μ ∧ (∫ x in S, f x ∂μ) = 0) :
    let T := fun x => bandCurlPair (N x) (v x)
      (u x • gapBaseGradient S a x + a x • w x)
    IntegrableOn T S μ ∧ (∫ x in S, T x ∂μ) = 0 := by
  intro T
  obtain ⟨b,_,C,_,_,hb,_,hB,ht⟩ := higher_lip_approx hs ho hp.1 hl hk
  let G := fun n x => bandCurlPair (N x) (v x)
    (u x • gapBaseGradient S (b n) x + b n x • w x)
  have hm := measurableSet_gap_surface hs
  have he (n) : IntegrableOn (G n) S μ ∧ (∫ x in S, G n x ∂μ) = 0 := by
    obtain ⟨h₁,h₂⟩ := h (b n) (hb n).1 (hp.isCompact_inter (hb n).2.1 (hb n).2.2)
    have heq : EqOn (G n) (fun x => bandCurlPair (N x) (v x)
        (u x • gradient (b n) x + b n x • w x)) S := by
      intro x hx
      obtain ⟨g,hg,hgn⟩ := flux_normal_chart hs hx (hc x hx)
        (by filter_upwards [self_mem_nhdsWithin] with y hy using hn y hy)
      dsimp only [G]
      rw [higher_gradient_local hs hx hg ((hb n).1.differentiable one_ne_zero x),
        ← hgn.self_of_nhdsWithin hx]
      simp only [map_add,map_smul,map_sub,band_curl_normal,smul_zero,sub_zero]
    exact ⟨h₁.congr_fun heq.symm hm,(setIntegral_congr_fun hm heq).trans h₂⟩
  let M := fun x => C*(‖v x‖*‖u x‖ + ‖v x‖*‖w x‖)
  have hi : IntegrableOn M S μ :=
    ((hv.norm.integrable_mul hu.norm).add (hv.norm.integrable_mul hw.norm)).const_mul C
  have hdom (n) : ∀ᵐ x ∂(μ).restrict S, ‖G n x‖ ≤ M x := by
    filter_upwards [ae_restrict_mem hm] with x hx
    obtain ⟨h₁,h₂⟩ := hB n x hx
    unfold G M
    rw [Real.norm_eq_abs]
    refine (band_curl_bound (hn x hx).1 _ _).trans ?_
    rw [one_mul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs (b n x)]
    refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
      (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))) (norm_nonneg _)).trans_eq ?_
    ring
  have ht' : ∀ᵐ x ∂(μ).restrict S, Tendsto (fun n => G n x) atTop (𝓝 (T x)) := by
    filter_upwards [ht] with x hx
    exact band_moment_pair_limit (N := N x) (v := v x) (w := w x) (u := u x)
      (a := fun n => b n x) (b := fun n => gapBaseGradient S (b n) x) hx
  have ha (n) := (he n).1.aestronglyMeasurable
  have hlim := tendsto_integral_of_dominated_convergence M ha hi hdom ht'
  exact ⟨⟨aestronglyMeasurable_of_tendsto_ae atTop ha ht',
    hasFiniteIntegral_of_dominated_convergence hi.hasFiniteIntegral hdom ht'⟩,
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (he n).2.symm)⟩

end RemovableSingularityLean.Weights
