/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeLow
public import RemovableSingularityLean.OneSidedCurvature.TubeMarginCutoff
import RemovableSingularityLean.OneSidedCurvature.TubeIIntegral
import RemovableSingularityLean.OneSidedCurvature.TubeLowWeak
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.RemovalCriteria.PlaneWindow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interior tilt estimate in a slab

§4. Test the slab estimate with a cutoff equal to one on the
compact inner set. Bound both terms of the cutoff energy by a constant
times the inverse squared margin. The argument includes zero slab width.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Metric MeasureTheory LocalGeometry RemovalCriteria
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "B" => ball (0 : E3) 1
local notation "μ" => surfaceMeasure E3
local notation "E" => ENNReal.ofReal
local notation "D" => fderiv ℝ

private theorem tube_slab_cost {S : Set E3} {χ : E3 → ℝ} {a r : ℝ}
    (hm : MeasurableSet S) (hr : r ∈ Ioc (0 : ℝ) 1) (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hd : ∀ x ∈ S, ‖gapBaseGradient S χ x‖ ≤ a / r) :
    E (∫ y in S, χ y ^ 2 + ‖gapBaseGradient S χ y‖ ^ 2 ∂μ) ≤
      E ((1 + a ^ 2) / r ^ 2) * μ S := by
  let R := fun y => χ y ^ 2 + ‖gapBaseGradient S χ y‖ ^ 2
  by_cases hi : IntegrableOn R S μ
  · have hn : ∀ᵐ y ∂(μ).restrict S, 0 ≤ R y :=
      Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [ofReal_integral_eq_lintegral_ofReal hi hn,← setLIntegral_const]
    refine setLIntegral_mono' hm fun y hy => ENNReal.ofReal_le_ofReal ?_
    have h₁ : 1 ≤ 1 / r ^ 2 := (one_le_div (pow_pos hr.1 _)).mpr (pow_le_one₀ hr.1.le hr.2)
    rw [add_div,← div_pow]
    exact add_le_add ((pow_le_one₀ (hχ y).1 (hχ y).2).trans h₁)
      (pow_le_pow_left₀ (norm_nonneg _) (hd y hy) 2)
  rw [integral_undef hi,ENNReal.ofReal_zero]
  exact zero_le

theorem tube_slab_tilt {L l Λ : ℝ} (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
    ∀ {S U : Set E3} {e : E3} {w : E3 → ℝ} {K : Set E3} {r ε : ℝ},
      let h := graphHeight e w
      let f := tubeTilt S e w
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖D w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖D (D w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → proper_in S U →
      stationary F S U → (∀ y ∈ S, y + (-h y) • e ∈ U) →
      0 ≤ ε → (∀ x ∈ S, |h x| ≤ ε) → IsCompact K → r ∈ Ioc (0 : ℝ) 1 →
      cthickening r K ⊆ U →
      (∫⁻ y in S ∩ K, E (f y ^ 2) ∂μ) ≤ E (C * ε ^ 2 / r ^ 2) * μ S := by
  obtain ⟨c,hc,hlow⟩ := tube_low_uniform hl hΛ hL hJ₀
  obtain ⟨a,_,hcut⟩ := tube_margin_cutoff
  refine ⟨c * (1 + a ^ 2),by positivity,?_⟩
  intro F hb hh hf hell hJ S U e w K r ε h f ho hu he hw hd hm href hs hp hstat hfoot hε
    hslab hk hr hku
  obtain ⟨χ,hχ,hkχ,htχ,hχ₀,hχ₁,hD⟩ := hcut hk hr.1 hku
  obtain ⟨hcomp,hlip,hgrad⟩ := tube_i_cutoff hs hp (Subset.refl U) hχ hkχ htχ hD
  rw [inter_eq_self_of_subset_left hp.1] at hcomp hlip
  have hest := (hlow hb hh hf hell hJ ho hu he hw hd hm href hs hp hstat hfoot
    hlip hcomp).2 ε hε hslab
  let G := fun y => χ y ^ 2 * f y ^ 2
  have hfin : ∀ Z ⊆ S, IsCompact Z → μ Z < ⊤ := by
    intro Z hZ hck
    refine finite_area_of_compact_c1 ?_ hck hZ
    intro x hx
    obtain ⟨g,hg⟩ := hs x hx
    exact ⟨g,hg.1.of_le (by norm_num),hg.2⟩
  have hcf := (weight_tilt hs he (fun y hy => hw y (hp.1 hy))
    (fun y hy => hd y (hp.1 hy)) 0).1
  have hG : ContinuousOn G S := (hχ.continuous.continuousOn.pow 2).mul (hcf.pow 2)
  have hsub : tsupport G ⊆ tsupport χ := by
    refine closure_minimal (fun y hy => ?_) (isClosed_tsupport _)
    by_contra hy'
    exact hy (by simp [G,image_eq_zero_of_notMem_tsupport hy'])
  have hi := tube_low_integrable hs ho hp.1 hfin hp hG
    (hkχ.isCompact.of_isClosed_subset (isClosed_tsupport _) hsub) (hsub.trans htχ)
  have hms := measurableSet_gap_surface hs
  have hleft : (∫⁻ y in S ∩ K, E (f y ^ 2) ∂μ) ≤ ∫⁻ y in S, E (G y) ∂μ := by
    refine le_trans ?_ (lintegral_mono_set (show S ∩ K ⊆ S from inter_subset_left))
    refine setLIntegral_mono' (hms.inter hk.measurableSet) fun y hy => ?_
    simp only [G,hχ₁ y hy.2,one_pow,one_mul,le_refl]
  have hn : ∀ᵐ y ∂(μ).restrict S, 0 ≤ G y :=
    Eventually.of_forall fun y => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hleft
  refine (hleft.trans (ENNReal.ofReal_le_ofReal hest)).trans ?_
  have hpos : 0 ≤ c * ε ^ 2 := mul_nonneg hc.le (sq_nonneg _)
  rw [ENNReal.ofReal_mul hpos]
  refine (mul_le_mul_right (tube_slab_cost hms hr hχ₀ hgrad) _).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul hpos,
    show c * ε ^ 2 * ((1 + a ^ 2) / r ^ 2) = c * (1 + a ^ 2) * ε ^ 2 / r ^ 2 by ring]

end RemovableSingularityLean.OneSidedCurvature
