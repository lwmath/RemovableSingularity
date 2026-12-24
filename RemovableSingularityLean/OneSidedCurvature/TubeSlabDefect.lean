/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeD
public import RemovableSingularityLean.OneSidedCurvature.TubeMarginCutoff
import RemovableSingularityLean.OneSidedCurvature.TubeQIntegral
import RemovableSingularityLean.OneSidedCurvature.HigherAbsorb
import RemovableSingularityLean.OneSidedCurvature.MassCutGradient
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Positivity

/-!
# Curvature defect on a slab about a stationary graph

§4. A cutoff in the closed thickening of a compact set localizes
the defect inequality. Bounding the height by the slab width leaves the
tilt on that thickening and the total surface area.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory LocalGeometry RemovalCriteria Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3
local notation "B" => ball (0 : E3) 1

theorem tube_slab_defect {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
    ∀ {S U : Set E3} {e : E3} {w : E3 → ℝ} {K : Set E3} {r ε : ℝ},
      let h := graphHeight e w
      let f := tubeTilt S e w
      let d := tubeDefect S (leafNormal h) (tubeReference e w)
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e)) →
      (∀ z ∈ U, ‖fderiv ℝ w (z - ⟪e,z⟫ • e)‖ ≤ 1) →
      (∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ w) (z - ⟪e,z⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → proper_in S U →
      stationary F S U → stable F S U →
      (∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
        ∃ N : E3 → E3, ContinuousOn N (S ∩ W) ∧
          ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
      (∀ y ∈ S, y + (-h y) • e ∈ U) → 0 ≤ ε → (∀ x ∈ S, |h x| ≤ ε) →
      IsCompact K → r ∈ Ioc (0 : ℝ) 1 → cthickening r K ⊆ U →
      (∫⁻ y in S ∩ K, E (d y ^ 2) ∂μ) ≤ E (C / r ^ 2) *
        ((∫⁻ y in S ∩ cthickening r K, E (f y ^ 2) ∂μ) + E (ε ^ 2) * μ S) := by
  obtain ⟨B₀,hB,hD⟩ := tube_d_uniform hl hL hJ₀
  obtain ⟨A,hA,hcut⟩ := tube_margin_cutoff
  refine ⟨B₀ * (1 + A ^ 2),by positivity,?_⟩
  intro F hb hh hf hell hJ S U e w K r ε h f d ho hu he hw hd hm href hs hp hstat hstable hor
    hfoot hε hheight hk hr hth
  let V := cthickening r K
  have hv : MeasurableSet V := isClosed_cthickening.measurableSet
  obtain ⟨χ,hχ,hkχ,htχ,hn,h₁,hlχ⟩ := hcut hk hr.1 (Subset.rfl : cthickening r K ⊆ V)
  have hk' : HasCompactSupport (S.domRestrict χ) := by
    have hc : IsCompact ((Subtype.val : S → E3) ⁻¹' tsupport χ) := by
      rw [Subtype.isCompact_iff,image_preimage_eq_inter_range,Subtype.range_coe,inter_comm]
      exact hp.isCompact_inter hkχ (htχ.trans hth)
    exact HasCompactSupport.of_support_subset_isCompact hc fun x hx =>
      subset_tsupport χ (show x.val ∈ Function.support χ from hx)
  obtain ⟨M,hM⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hkχ hχ one_ne_zero
  obtain ⟨hi,hj,hbound⟩ := hD hb hh hf hell hJ ho hu he hw hd hm href hs hp.1 hstat
    hstable hor hfoot hk' ⟨M,hM.lipschitzOnWith⟩
  have hz : ∀ x ∈ S, x ∉ V → χ x = 0 ∧ gapBaseGradient S χ x = 0 := by
    intro x hx hx'
    have hzero := notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport χ from mt (@htχ x) hx')
    refine ⟨hzero.self_of_nhds,?_⟩
    simp [gapBaseGradient,gapTangentialGradient,gradientWithin,
      (hzero.filter_mono nhdsWithin_le_nhds).fderivWithin_eq_of_mem hx]
  have hloc := tube_q_integral (h := h) (d := d) (f := f) (H := fun _ => 1) (β := 0)
    hs hk.measurableSet hv hB (fun x hx => by simp [h₁ x hx.2]) hz hi hj hbound
  simp only [Real.one_rpow,one_mul] at hloc
  refine hloc.trans ?_
  have hr' := hr.1
  let C := B₀ * (1 + A ^ 2) / r ^ 2
  have hC : 0 ≤ C := by unfold C; positivity
  have hmeas := (measurableSet_gap_surface hs).inter hv
  rw [mul_add]
  refine le_trans (higher_lintegral_split (f := fun x => f x ^ 2) (g := fun _ => ε ^ 2)
    hmeas hB.le hC hC aemeasurable_const ?_) ?_
  · intro x hx
    have hg := (mass_cut_gradient hs hx.1 (hχ.differentiable one_ne_zero x)).trans (hlχ x)
    have hχ' : χ x ^ 2 + ‖gapBaseGradient S χ x‖ ^ 2 ≤ (1 + A ^ 2) / r ^ 2 := by
      rw [add_div,← div_pow]
      exact add_le_add ((pow_le_one₀ (hn x).1 (hn x).2).trans
        ((one_le_div (pow_pos hr' 2)).mpr (pow_le_one₀ hr'.le hr.2)))
        (pow_le_pow_left₀ (norm_nonneg _) hg 2)
    have hh' : h x ^ 2 ≤ ε ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hε]; exact hheight x hx.1)
    rw [← mul_add,← mul_assoc,show C = B₀ * ((1 + A ^ 2) / r ^ 2) by rw [← mul_div_assoc]]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hχ' hB.le) (add_le_add le_rfl hh')
      (by positivity) (by positivity)
  rw [setLIntegral_const]
  exact add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right (measure_mono inter_subset_left) _) _)

end RemovableSingularityLean.OneSidedCurvature
