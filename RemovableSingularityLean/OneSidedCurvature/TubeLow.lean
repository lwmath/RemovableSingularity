/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeLowLimit
public import RemovableSingularityLean.OneSidedCurvature.TubeDivBound
import RemovableSingularityLean.OneSidedCurvature.TubeLowFlux
import RemovableSingularityLean.OneSidedCurvature.TubeLowWeak
import RemovableSingularityLean.OneSidedCurvature.TubeLowRamp
import RemovableSingularityLean.OneSidedCurvature.TubeHeightJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Low-height and slab tilt estimates

§4. Both bounds use the same constant. No area assumption
on a level set and no continuous choice of normal is required.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology MeasureTheory LocalGeometry FiniteGenus RemovalCriteria Metric
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3

local notation "B" => ball (0 : E3) 1

theorem tube_low_uniform {l L M : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hM : 0 ≤ M) {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F x n ∧ F x n ≤ L) →
      (∀ x ∈ B, ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z) →
      (∀ x ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,z)) →
      (∀ x ∈ B, ∀ z, ‖z‖ = 1 → ∀ v, ⟪z,v⟫ = 0 →
        l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F x)) z v v) →
      tubeChordBounds F J₀ →
    ∀ {S U : Set E3} {e : E3} {w ζ : E3 → ℝ},
      let h := graphHeight e w
      let f := tubeTilt S e w
      let est := fun (s : ℝ) (A : Set E3) =>
        (∫ x in A, ζ x ^ 2 * f x ^ 2 ∂μ) ≤
          K * s ^ 2 * ∫ x in A, ζ x ^ 2 + ‖gapBaseGradient S ζ x‖ ^ 2 ∂μ
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ w) (y - ⟪e,y⟫ • e)‖ ≤ M) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → proper_in S U →
      stationary F S U → (∀ x ∈ S, x + (-h x) • e ∈ U) →
      (∃ b, LipschitzOnWith b ζ S) → HasCompactSupport (S.domRestrict ζ) →
      ((∀ x ∈ S, 0 ≤ h x) → ∀ τ : ℝ, 0 ≤ τ → ∀ s : ℝ, 0 < s →
        est s {x ∈ S | h x + τ < s}) ∧
      (∀ ε : ℝ, 0 ≤ ε → (∀ x ∈ S, |h x| ≤ ε) → est ε S) := by
  obtain ⟨c,C₁,hc,hC₁,hflux⟩ := tube_low_flux hl hL hJ₀
  obtain ⟨C₂,hC₂,hdiv⟩ := tube_div_bound_uniform hl hM hJ₀
  let C := max C₁ C₂
  have hC : 0 < C := hC₁.trans_le (le_max_left _ _)
  refine ⟨(C + 4 * C ^ 2 / c) / (c/2),by positivity,?_⟩
  intro F hb hh hf hell hjet S U e w ζ h f est ho hu he hw hd hm href hs hp hstat hfoot hlip hk
  have hb' (x) (hx : x ∈ B) n hn := (hb x hx n hn).1
  have hf' (x) (hx : x ∈ B) z (hz : z ≠ 0) : ContDiffAt ℝ 2 (Function.uncurry F) (x,z) :=
    (hf x hx z hz).of_le (by norm_num)
  have hB : U ⊆ B := hu.trans (closedBall_subset_ball (by norm_num))
  have hhc (x) (hx : x ∈ U) : ContDiffAt ℝ 1 h x :=
    (tube_height_jet he hw hd hm hx).1.of_le (by norm_num)
  have hY (x) (hx : x ∈ U) : ContDiffAt ℝ 1 (tubeDirection F h) x := by
    obtain ⟨hr,hv,_⟩ := tube_height_jet he hw hd hm hx
    exact (tube_direction_regular hl hb' hf' (hB hx) hr
      (norm_pos_iff.mp (zero_lt_one.trans_le hv.1))).2.2
  obtain ⟨ν,hν,_,hn⟩ := exists_measurable_unit_normal hs
  let W := fun x => tubeFlux (F x) ‖gradient h x‖ (leafNormal h x) (ν x)
  let d := fun x => firstVariationDensity F (tubeDirection F h) x (ν x)
  have hw' (x) (hx : x ∈ S) := hw x (hp.1 hx)
  have hd' (x) (hx : x ∈ S) := hd x (hp.1 hx)
  obtain ⟨htilt,hf₁,_⟩ := weight_tilt hs he hw' hd' 0
  have hbound (s : ℝ) (x) (hx : x ∈ S) (hx' : |h x| ≤ s) :
      |d x| ≤ C * (f x + s) ∧ c * f x ^ 2 ≤ fderiv ℝ h x (W x) ∧
      ∀ v : E3 → ℝ, DifferentiableAt ℝ v x →
        |fderiv ℝ v x (W x)| ≤ C * f x * ‖gapBaseGradient S v x‖ := by
    obtain ⟨ha,hb''⟩ := hflux hb hh hf hell hjet hs hx (hu (hp.1 hx)) (hn x hx) he hw' hd'
    have hfx : 0 ≤ f x := (hf₁ x hx).1
    refine ⟨(hdiv hb' hh hf hjet ho hu he hw hd hm href hs hx (hp.1 hx)
      (hfoot x hx) (hn x hx)).trans ?_,ha,?_⟩
    · exact mul_le_mul (le_max_right _ _) (add_le_add_right hx' _) (by positivity) hC.le
    intro v hv
    exact (hb'' v hv).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hfx) (norm_nonneg _))
  have hweak (φ : E3 → ℝ) := tube_low_weak hl hb' hh hf' (φ := φ) hs hstat hB hν hn ho hY
  have hmeas := measurableSet_gap_surface hs
  constructor
  · intro hpos τ ht s hsp
    obtain ⟨q,r,hq,hzero,hlim⟩ := tube_low_ramp hsp ht
    have hcont : ContinuousOn (fun x => h x + τ) U :=
      (show ContinuousOn h U from fun x hx =>
        (hhc x hx).continuousAt.continuousWithinAt).add continuousOn_const
    have hA : MeasurableSet {x ∈ S | h x + τ < s} := by
      have hm' := hmeas.inter (hcont.isOpen_inter_preimage ho (isOpen_Iio (a := s))).measurableSet
      rw [← inter_assoc, inter_eq_self_of_subset_left hp.1] at hm'
      exact hm'
    refine tube_low_limit (d := d) (W := W) hs hp ho hA (fun _ hx => hx.1) hhc htilt hf₁ hq
      ?_ (fun x hx => hlim _ (hpos x hx.1) hx.2) hc hC hsp.le ?_ hweak hlip hk
    · exact fun n x hx ho' => hzero n _ (le_of_not_gt fun h' => ho' ⟨hx,h'⟩)
    intro x hx
    apply hbound s x hx.1
    rw [abs_of_nonneg (hpos x hx.1)]
    exact (le_add_of_nonneg_right ht).trans hx.2.le
  intro ε hε hslab
  refine tube_low_limit (d := d) (W := W) (q := fun _ t => -t) (r := fun _ _ => 1)
    hs hp ho hmeas (Subset.refl _) hhc htilt hf₁ ?_ (fun _ _ hx h' => (h' hx).elim)
    ?_ hc hC hε (fun x hx => hbound ε x hx (hslab x hx)) hweak hlip hk
  · exact fun n => ⟨contDiff_id.neg,continuous_const,fun t => (hasDerivAt_id' t).neg⟩
  intro x hx
  exact ⟨tendsto_const_nhds,fun _ => ⟨zero_le_one,le_rfl,by simpa using hslab x hx⟩⟩

theorem tube_low {F : E3 → E3 → ℝ} {l L M : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hM : 0 ≤ M) (hb : ∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F x n ∧ F x n ≤ L)
    (hh : ∀ x ∈ B, ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z)
    (hf : ∀ x ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,z))
    (hell : ∀ x ∈ B, ∀ z, ‖z‖ = 1 → ∀ v, ⟪z,v⟫ = 0 →
      l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F x)) z v v) :
    ∃ K : ℝ, 0 < K ∧ ∀ {S U : Set E3} {e : E3} {w ζ : E3 → ℝ},
      let h := graphHeight e w
      let f := tubeTilt S e w
      let est := fun (s : ℝ) (A : Set E3) =>
        (∫ x in A, ζ x ^ 2 * f x ^ 2 ∂μ) ≤
          K * s ^ 2 * ∫ x in A, ζ x ^ 2 + ‖gapBaseGradient S ζ x‖ ^ 2 ∂μ
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ w) (y - ⟪e,y⟫ • e)‖ ≤ M) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → proper_in S U →
      stationary F S U → (∀ x ∈ S, x + (-h x) • e ∈ U) →
      (∃ b, LipschitzOnWith b ζ S) → HasCompactSupport (S.domRestrict ζ) →
      ((∀ x ∈ S, 0 ≤ h x) → ∀ τ : ℝ, 0 ≤ τ → ∀ s : ℝ, 0 < s →
        est s {x ∈ S | h x + τ < s}) ∧
      (∀ ε : ℝ, 0 ≤ ε → (∀ x ∈ S, |h x| ≤ ε) → est ε S) := by
  obtain ⟨J₀,hJ₀,hjet⟩ := tube_chord_bounds_exists hf
  obtain ⟨K,hK,h⟩ := tube_low_uniform hl hL hM hJ₀
  exact ⟨K,hK,h hb hh hf hell hjet⟩

end RemovableSingularityLean.OneSidedCurvature
