/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.TietzeExtension
import RemovableSingularityLean.LocalGeometry.GBWeakMoment

/-!
# Weak derivatives from difference quotients

§2. A bound for the integer moments of forward difference
quotients on an interior disk gives weak derivatives on that disk.
The extension to a continuous function on the plane affects neither
the small quotients nor the test integrals.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology MeasureTheory Metric

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem test_shift_eq {F φ : Plane → ℝ} (hF : Continuous F)
    (hc : Continuous φ) (hs : HasCompactSupport φ) (t : ℝ) (e : Plane) :
    (∫ x, t⁻¹ • (φ (x + t • (-e)) - φ x) * F x) =
      ∫ x, (F (x + t • e) - F x) / t * φ x := by
  have he : (∫ x, F (x + t • e) * φ x) = ∫ x, F x * φ (x + t • (-e)) := by
    rw [← integral_add_right_eq_self _ (t • (-e))]
    simp
  have h : (∫ x, F x * (φ (x + t • (-e)) - φ x)) =
      ∫ x, (F (x + t • e) - F x) * φ x := by
    simp_rw [mul_sub, sub_mul]
    have h₀ := (hF.mul hc).integrable_of_hasCompactSupport (μ := volume) hs.mul_left
    have h₁ := ((hF.comp (continuous_add_const (t • e))).mul hc).integrable_of_hasCompactSupport
      (μ := volume) hs.mul_left
    have h₂ := (hF.mul (hc.comp (continuous_add_const (t • (-e))))).integrable_of_hasCompactSupport
      (μ := volume) (hs.comp_homeomorph (Homeomorph.addRight (t • (-e)))).mul_left
    rw [integral_sub, integral_sub, he] <;> assumption
  simp only [smul_eq_mul, div_eq_inv_mul, mul_assoc, integral_const_mul]
  simp_rw [mul_comm _ (F _), h]

private theorem test_difference_tendsto {F φ : Plane → ℝ} {r : ℝ}
    (hF : Continuous F) (hc : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (hr : tsupport φ ⊆ ball 0 r) (e : Plane) :
    Tendsto (fun t : ℝ => ∫ x in ball 0 r, (F (x + t • e) - F x) / t * φ x)
      (𝓝[>] 0) (𝓝 (-(∫ x in ball 0 r, F x * fderiv ℝ φ x e))) := by
  obtain ⟨_, hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hc one_ne_zero
  have ht := hl.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul'
    (μ := volume) hs hF (-e)
  have he (x : Plane) : lineDeriv ℝ φ x (-e) * F x = -(F x * fderiv ℝ φ x e) := by
    rw [((hc.differentiable one_ne_zero) x).lineDeriv_eq_fderiv, map_neg, neg_mul, mul_comm]
  simp_rw [test_shift_eq hF hc.continuous hs, he, integral_neg] at ht
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    have hd : fderiv ℝ φ x = 0 := Function.notMem_support.mp
      (fun h => hx (hr (support_fderiv_subset ℝ h)))
    simp [hd])]
  refine ht.congr' (Eventually.of_forall fun t => ?_)
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hφ : φ x = 0 := Function.notMem_support.mp (fun h => hx (hr (subset_tsupport _ h)))
  rw [hφ, mul_zero]

private theorem disk_memLp_of_continuous {F : Plane → ℝ} (hF : Continuous F)
    (r : ℝ) (p : ENNReal) : MemLp F p (volume.restrict (ball 0 r)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Plane) r).exists_bound_of_continuousOn
    hF.continuousOn
  have : IsFiniteMeasure (volume.restrict (ball (0 : Plane) r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  apply MemLp.of_bound hF.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact hC x (ball_subset_closedBall hx)

private theorem test_extension {F : Plane → ℝ} {r R : ℝ}
    (hr : r < R) (hF : ContinuousOn F (ball 0 R)) (e : Plane) :
    ∃ G : Plane → ℝ, Continuous G ∧ EqOn G F (ball 0 r) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ ball (0 : Plane) r, G (x + t • e) = F (x + t • e) := by
  obtain ⟨s, hs, hs'⟩ := exists_between hr
  let K := closedBall (0 : Plane) s
  have hk : ContinuousOn F K := hF.mono (closedBall_subset_ball hs')
  let u : C(↥K, ℝ) := ⟨K.domRestrict F, continuousOn_iff_continuous_domRestrict.mp hk⟩
  obtain ⟨G, hG⟩ := u.exists_restrict_eq isClosed_closedBall
  have he : EqOn G F K := fun x hx => DFunLike.congr_fun hG ⟨x, hx⟩
  refine ⟨G, G.continuous, he.mono ((ball_subset_ball hs.le).trans ball_subset_closedBall), ?_⟩
  have ht : Tendsto (fun t : ℝ => ‖t • e‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_id.smul (continuous_const (y := e))).norm.continuousWithinAt
      (x := (0 : ℝ)) (s := Ioi 0)).tendsto
  filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hs))] with t ht'
  intro x hx
  exact he (mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans
    (by linarith [mem_ball_zero_iff.mp hx])))

/-- Interior weak derivative, with the Lᵖ bound in terms of any higher
integer moment bound for the forward quotients. The integer must also
be at least two for weak compactness in L². -/
theorem exists_weak_derivative_of_moment {F : Plane → ℝ} {e : Plane}
    {r R M p : ℝ} {n : ℕ} (hr : r < R) (hF : ContinuousOn F (ball 0 R))
    (hp : 1 < p) (hn : 2 ≤ n) (hpn : p ≤ n)
    (hM : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (∫ x in ball 0 r, |(F (x + t • e) - F x) / t| ^ n) ≤ M) :
    ∃ g : Plane → ℝ, MemLp g (ENNReal.ofReal p) (volume.restrict (ball 0 r)) ∧
      lpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 r)) ≤
        M ^ (n : ℝ)⁻¹ * (volume.real (ball (0 : Plane) r)) ^ (1 / p - 1 / (n : ℝ)) ∧
      ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 r →
        (∫ x in ball 0 r, g x * φ x) = -(∫ x in ball 0 r, F x * fderiv ℝ φ x e) := by
  obtain ⟨G, hc, he, ht⟩ := test_extension hr hF e
  let f := fun (t : ℝ) (x : Plane) => (G (x + t • e) - G x) / t
  let μ := volume.restrict (ball (0 : Plane) r)
  have : IsFiniteMeasure μ :=
    ⟨by unfold μ; rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hf (t) : MemLp (f t) n μ := disk_memLp_of_continuous
    (((hc.comp (continuous_add_const _)).sub hc).div_const _) _ _
  have hm : ∀ᶠ t : ℝ in 𝓝[>] 0, (∫ x, |f t x| ^ n ∂μ) ≤ M := by
    filter_upwards [hM, ht] with t hm' ht'
    refine le_trans (le_of_eq ?_) hm'
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    dsimp only [f]
    rw [ht' x hx, he hx]
  obtain ⟨g, hg, hb, hh⟩ := exists_lp_limit_of_moment hp hn hpn f hf hm
  refine ⟨g, hg, ?_, fun φ hφ hs hs' => ?_⟩
  · simpa only [μ, Measure.real, Measure.restrict_apply_univ] using hb
  · have htest := hh φ (disk_memLp_of_continuous hφ.continuous _ _) _
      (test_difference_tendsto hc hφ hs hs' e)
    refine htest.trans (congrArg Neg.neg ?_)
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    exact congrArg (· * fderiv ℝ φ x e) (he hx)

end RemovableSingularityLean.LocalGeometry
