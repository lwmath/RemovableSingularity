/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWeightTest
import RemovableSingularityLean.OneSidedCurvature.TubeWeightJet
import RemovableSingularityLean.OneSidedCurvature.HigherPatchStability
import RemovableSingularityLean.OneSidedCurvature.HigherWindowVariation
import RemovableSingularityLean.OneSidedCurvature.HigherLipJet
import RemovableSingularityLean.OneSidedCurvature.TubeProductJet
import RemovableSingularityLean.OneSidedCurvature.TubeProductLip
import RemovableSingularityLean.LocalGeometry.SVCover
import RemovableSingularityLean.LocalGeometry.JOEstimates
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The weighted logarithmic energy bound

§4. Test on a relatively compact oriented window with
χ²m, using the relative product rule. The signed difference between
the energies has an integrable majorant of integral zero.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

theorem tube_weight_energy {L l Λ : ℝ} (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 ≤ L)
    {J₁ : ℝ} (hJ₁ : 0 < J₁) {p : ℝ} (hp : 0 < p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₁ →
    ∀ {S U W : Set E3} {N : E3 → E3} {e : E3} {w χ : E3 → ℝ} {η τ : ℝ},
      let h := graphHeight e w
      let N₀ := leafNormal h
      let d := tubeDefect S N₀ (tubeReference e w)
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖D w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖D (D w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → stationary F S U →
      S ⊆ U → (∀ x ∈ S, x + (-h x) • e ∈ U) → η ∈ Ioo (0 : ℝ) 1 →
      0 < τ → (∀ x ∈ S, 0 ≤ h x ∧ h x + τ ≤ 1) →
      IsOpen W → IsCompact (closure W) → closure W ⊆ U →
      ContinuousOn N (S ∩ W) → (∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
      HasCompactSupport ((S ∩ W).domRestrict χ) → (∃ K, LipschitzOnWith K χ (S ∩ W)) →
      ∃ J : E3 → ℝ, IntegrableOn J (S ∩ W) μ ∧ (∫ y in S ∩ W, J y ∂μ) = 0 ∧
        ∀ᵐ y ∂(μ).restrict (S ∩ W),
          let s := tubeLogSquare F e w N τ
          let a := (2 * s y)⁻¹ • gapBaseGradient S s y
          let H := h y + τ
          let m := tubeLogWeight F e w N τ (p + η) η
          let f := tubeTilt S e w y
          let b := η • a - ((p + η) / H) • gapBaseGradient S h y
          χ y ^ 2 * m y * (l / 4 * ‖b‖ ^ 2 + c * (f / H) ^ 2) -
            C * m y * (χ y ^ 2 * (1 + d y ^ 2 + (f ^ 2 / H) ^ 2) +
              ‖gapBaseGradient S χ y‖ ^ 2) ≤ J y := by
  obtain ⟨c,C,hc,hC,hlog⟩ := tube_log_height hΛ hl hL hJ₁ hp
  obtain ⟨E,hE,htest⟩ := tube_weight_test hl hC hJ₁
  refine ⟨c,E,hc,hE,?_⟩
  intro F hb hh hf hell hjoint
    S U W N e w χ η τ h N₀ d ho hu he hw hd hm href hs hstat hsu hfoot hη hτ hH
    hW hkW hWU hN hn hk hlip
  let m := tubeLogWeight F e w N τ (p + η) η
  let s := tubeLogSquare F e w N τ
  let ψ := χ ^ 2 * m
  have hB : U ⊆ B := hu.trans (closedBall_subset_ball (by norm_num))
  have hb' (x) (hx : x ∈ B) n hn := (hb x hx n hn).1
  have hmeas := (higher_window_measure hl hb' hstat hB hW hkW hWU).1
  have hpos (x) (hx : x ∈ S) : 0 < h x + τ := add_pos_of_nonneg_of_pos (hH x hx).1 hτ
  have hloc := (tube_log_lip hl hL hh hf hell ho hu he hw hd hm hs hsu hW hN hn
    hpos (p + η) η e).1
  have hjet := tube_weight_jet hl hL hh hf hell ho hu he hw hd hm hs hsu hW hN hn hpos (p + η) η
  obtain ⟨hk',hlip'⟩ := (tube_product_lip hk hlip hloc).2
  obtain ⟨J,hJ,hzero,hj⟩ := hlog hb hh hf hell hjoint ho hu he hw hd hm href hs hstat hsu hfoot hη hτ hH
    hW hkW hWU hN hn hk' hlip' (fun y hy => mul_nonneg (sq_nonneg _) (hjet y hy).1.le)
  refine ⟨J,hJ,hzero,?_⟩
  have hprod := tube_square_product_jet (sv_cover hs hW hN hn) hlip hloc
  filter_upwards [ae_restrict_mem hmeas,hprod,hj] with y hy hprod' hj'
  let H := h y + τ
  let b := η • ((2 * s y)⁻¹ • gapBaseGradient S s y) - ((p + η) / H) • gapBaseGradient S h y
  let V := gapBaseGradient S χ y
  have heq (u : E3 → ℝ) : gapBaseGradient S u y = (svJet (S ∩ W) N u y).2 :=
    congrArg Prod.snd (higher_lip_jet hs hW hy (hn y hy) u)
  obtain ⟨hm₀,hgm,hb₀⟩ := hjet y hy
  have hG : gapBaseGradient S ψ y = χ y ^ 2 • (m y • b) + (2 * χ y * m y) • V := by
    rw [heq ψ,hprod',← heq m,← heq χ,hgm]
  have hyB := hB (hsu hy.1)
  have hn' := (hn y hy).1
  have hreg := hf y hyB _ (norm_ne_zero_iff.mp (hn'.trans_ne one_ne_zero))
  have hp₁ := hell y hyB _ hn' b hb₀
  have hp₂ := joP_bound hreg
    (hjoint y (hu (hsu hy.1)) _ (by rw [hn']; constructor <;> norm_num)).2.1 b V
  have hq : 0 ≤ tubeTilt S e w y ^ 2 / H := div_nonneg (sq_nonneg _) (hpos y hy.1).le
  refine (htest (χ := χ y) (d := d y) (z := tubeTilt S e w y / H) (c := c)
    hm₀.le hq hp₁ hp₂).trans ?_
  dsimp only at hj'
  rw [show gapBaseGradient S _ y = _ from hG] at hj'
  exact hj'


end RemovableSingularityLean.OneSidedCurvature
