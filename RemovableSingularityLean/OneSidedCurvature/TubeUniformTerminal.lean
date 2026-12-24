/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallExclude
public import RemovableSingularityLean.OneSidedCurvature.HigherPatchStability
public import RemovableSingularityLean.OneSidedCurvature.TubeChordBounds
import RemovableSingularityLean.OneSidedCurvature.HigherFromStability
import RemovableSingularityLean.OneSidedCurvature.MassWeightedWindow
import RemovableSingularityLean.OneSidedCurvature.MassCutGradient
import RemovableSingularityLean.OneSidedCurvature.TubeMarginCutoff
import RemovableSingularityLean.OneSidedCurvature.Unweighted
import RemovableSingularityLean.Foundations.Extension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform terminal exclusion with a prescribed margin

§4. A margin of width d allows the
intermediate ball of radius d/2 and a cutoff of width d/4. The
inverse moment on the inner ball therefore has a common constant
before choosing the integrand, region, surface or center.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory LocalGeometry RemovalCriteria
open scoped ENNReal RealInnerProductSpace

local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3
local notation "B" => ball (0 : E3) 1

private theorem tube_uniform_inverse {l J₀ : ℝ} (hl : 0 < l) (hJ₀ : 0 < J₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d : ℝ}, 0 < d → ∃ A : ℝ, 0 < A ∧
    ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) →
      tubeChordBounds F J₀ →
    ∀ {U S : Set E3} {x : E3}, IsOpen U → U ⊆ closedBall 0 (1 / 2) →
      embedded_surface S → stationary F S U → proper_in S U → stable F S U →
      (∀ V : Set E3, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
        ∃ N : E3 → E3, ContinuousOn N (S ∩ V) ∧
          ∀ y ∈ S ∩ V, euclideanUnitNormal S y (N y)) →
      closedBall x d ⊆ U ∩ ball 0 (1 / 4) →
      (∫⁻ y in S ∩ closedBall x (d / 4), E (cappedRadius S (d / 4) y ^ (-(2 + η))) ∂μ) ≤
        E A * μ (S ∩ U) := by
  obtain ⟨Cs, hCs, hstab⟩ := higher_stability_of_stable_uniform hl hJ₀
  obtain ⟨η₀, h₀, _, hhigher⟩ := higher_from_stability_uniform hl hJ₀ hCs
  obtain ⟨θ, hθ, hθ'⟩ := exists_between h₀
  obtain ⟨η, hη, hη'⟩ := exists_between hθ
  obtain ⟨D, hD, hhi⟩ := hhigher θ ⟨hθ, hθ'⟩
  obtain ⟨M, ρ, hM, hρ, htail⟩ := mass_weighted_window_uniform hl hJ₀
    (show 2 < 2 + θ by linarith only [hθ])
  obtain ⟨L, hL, hcut⟩ := tube_margin_cutoff
  refine ⟨η, hη, ?_⟩
  intro d hd
  have hd' : 0 < d / 4 := by positivity
  obtain ⟨A, hA, hmoment⟩ := unweighted_of_mass_and_higher hη hη'
    (lt_min (by positivity : 0 < d / 12) hρ) hM.le hD.le
    (div_nonneg hL.le hd'.le)
  refine ⟨A, hA, ?_⟩
  intro F hb hh hf hell hjet U S x ho hu hs hstat hp hstable hor hx
  let W := closedBall x (d / 2)
  have hk : IsCompact W := isCompact_closedBall _ _
  have hw : W ⊆ U ∩ ball 0 (1 / 4) :=
    (closedBall_subset_closedBall (half_le_self hd.le)).trans hx
  have hwu : W ⊆ U := hw.trans inter_subset_left
  have hvw : closedBall x (d / 4) ⊆ W := closedBall_subset_closedBall (by linarith only [hd])
  have hmargin : cthickening (d / 4) W ⊆ U := by
    rw [hk.cthickening_eq_biUnion_closedBall hd'.le]
    refine iUnion₂_subset fun y hy z hz => (hx (mem_closedBall.mpr ?_)).1
    have hy' : dist y x ≤ d / 2 := mem_closedBall.mp hy
    linarith only [dist_triangle z y x, mem_closedBall.mp hz, hy', hd]
  obtain ⟨w, hc, hcomp, hsu, hv, hone, hw'⟩ := hcut hk hd' hmargin
  have hest := hhi hb hh hf hell hjet hs hp ho hu hstat
    (hstab hb hh hf hell hjet hs hp ho hu hstat hstable hor)
  refine hmoment (u := w) hs hd' (inter_subset_inter_right S hvw) (inter_subset_inter_right S hwu)
    (hp.isCompact_inter hk hwu).measurableSet (fun y hy => hone y hy.2)
    (fun y hy => ⟨(hv y).1, (hv y).2, ?_⟩) (hest w hc hcomp hsu (fun y => (hv y).1)) ?_
  · exact (mass_cut_gradient hs hy.1 (hc.differentiable one_ne_zero y)).trans (hw' y)
  intro t ht
  obtain ⟨htd, htρ⟩ := le_min_iff.mp ht.2
  refine htail hb hh hf hell hjet hs (.of_open ho hp.1 hstat) hp ho hk hw ?_ ht.1
    (by linarith only [htd, hd]) htρ (fun _ => 1) (fun _ _ => contDiffWithinAt_const)
  intro y hy z hz
  have hy' : dist y x ≤ d / 4 := mem_closedBall.mp hy.2
  exact mem_closedBall.mpr (by linarith only [dist_triangle z y x, mem_closedBall.mp hz, hy', htd])

theorem tube_uniform_terminal_uniform {l J₀ : ℝ} (hl : 0 < l) (hJ₀ : 0 < J₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ {p b C : ℝ}, 0 < b → 0 < C → 2 * max 1 (b / η) < p / 2 - b →
    ∀ {d : ℝ}, d ∈ Ioc (0 : ℝ) 1 → ∃ ε ∈ Ioc (0 : ℝ) 1,
    ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) →
      tubeChordBounds F J₀ →
    ∀ {U : Set E3}, IsOpen U → U ⊆ closedBall 0 (1 / 2) →
    ∀ {S : Set E3} {h : E3 → ℝ} {τ : ℝ},
      embedded_surface S → stationary F S U → proper_in S U → stable F S U →
      (∀ V : Set E3, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
        ∃ N : E3 → E3, ContinuousOn N (S ∩ V) ∧
          ∀ y ∈ S ∩ V, euclideanUnitNormal S y (N y)) →
      (∀ z ∈ U, DifferentiableAt ℝ h z ∧ ‖fderiv ℝ h z‖ ≤ 2) →
      (∀ x ∈ S, 0 < h x) → τ ∈ Ioc (0 : ℝ) ε → μ S ≤ E (τ ^ (-b)) →
      (∫⁻ y in S, E ((h y + τ) ^ (-p)) ∂μ) ≤ E (C * τ ^ (-(p / 2)) * τ ^ (-b)) →
      ∀ x ∈ S, closedBall x d ⊆ U ∩ ball 0 (1 / 4) → τ < h x := by
  obtain ⟨η, hη, hinv⟩ := tube_uniform_inverse hl hJ₀
  refine ⟨η, hη, ?_⟩
  intro p b C hb' hC hp d hd
  obtain ⟨A, hA, hbound⟩ := hinv hd.1
  obtain ⟨ε, hε, hex⟩ := tube_wall_exclude hb' hη hA hC hp
  refine ⟨ε, hε, ?_⟩
  intro F hb hh hf hell hjet U ho hu S h τ hs hstat hproper hstable hor hgrad hpos hτ hμ hm x hx hxk
  have hd' : d / 4 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith only [hd.1], by linarith only [hd.2]⟩
  have hsub : closedBall x (d / 4) ⊆ U :=
    (closedBall_subset_closedBall (by linarith only [hd.1] : d / 4 ≤ d)).trans
      (hxk.trans inter_subset_left)
  have hc : ContinuousOn h S := fun y hy =>
    (hgrad y (hproper.1 hy)).1.continuousAt.continuousWithinAt
  refine hex hs hx (hproper.isCompact_inter (isCompact_closedBall _ _) hsub)
    inter_subset_left hd' hτ hc hpos ?_ ?_ hm
  · intro y hy hyx
    have hy' := mem_closedBall.mpr hyx
    have hdiff := (convex_closedBall x (d / 4)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hgrad z (hsub hz)).1) (fun z hz => (hgrad z (hsub hz)).2)
      (mem_closedBall_self hd'.1.le) hy'
    rw [Real.norm_eq_abs, ← dist_eq_norm] at hdiff
    exact ⟨⟨hy, hy'⟩, by linarith only [(le_abs_self _).trans hdiff]⟩
  · refine (hbound hb hh hf hell hjet ho hu hs hstat hproper hstable hor hxk).trans ?_
    rw [ENNReal.ofReal_mul hA.le]
    exact mul_le_mul_right ((measure_mono inter_subset_left).trans hμ) _

variable {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)

include hl hb hh hf hell in
theorem tube_uniform_terminal :
    ∃ η : ℝ, 0 < η ∧ ∀ {p b C : ℝ}, 0 < b → 0 < C → 2 * max 1 (b / η) < p / 2 - b →
    ∀ {d : ℝ}, d ∈ Ioc (0 : ℝ) 1 → ∃ ε ∈ Ioc (0 : ℝ) 1,
    ∀ {U : Set E3}, IsOpen U → U ⊆ closedBall 0 (1 / 2) →
    ∀ {S : Set E3} {h : E3 → ℝ} {τ : ℝ},
      embedded_surface S → stationary F S U → proper_in S U → stable F S U →
      (∀ V : Set E3, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
        ∃ N : E3 → E3, ContinuousOn N (S ∩ V) ∧
          ∀ y ∈ S ∩ V, euclideanUnitNormal S y (N y)) →
      (∀ z ∈ U, DifferentiableAt ℝ h z ∧ ‖fderiv ℝ h z‖ ≤ 2) →
      (∀ x ∈ S, 0 < h x) → τ ∈ Ioc (0 : ℝ) ε → μ S ≤ E (τ ^ (-b)) →
      (∫⁻ y in S, E ((h y + τ) ^ (-p)) ∂μ) ≤ E (C * τ ^ (-(p / 2)) * τ ^ (-b)) →
      ∀ x ∈ S, closedBall x d ⊆ U ∩ ball 0 (1 / 4) → τ < h x := by
  obtain ⟨J₀,hJ₀,hjet⟩ := tube_chord_bounds_exists hf
  obtain ⟨η,hη,h⟩ := tube_uniform_terminal_uniform hl hJ₀
  refine ⟨η,hη,?_⟩
  intro p b C hb' hC hp d hd
  obtain ⟨ε,hε,hterm⟩ := h hb' hC hp hd
  exact ⟨ε,hε,hterm hb hh hf hell hjet⟩

end RemovableSingularityLean.OneSidedCurvature
