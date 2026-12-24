/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeHeightAbsorb
import RemovableSingularityLean.OneSidedCurvature.TubeHeightWeak
import RemovableSingularityLean.OneSidedCurvature.TubeHeightTest
import RemovableSingularityLean.OneSidedCurvature.TubeHeightJet
import RemovableSingularityLean.OneSidedCurvature.TubeTiltLip
import RemovableSingularityLean.OneSidedCurvature.TubeDivBound
import RemovableSingularityLean.OneSidedCurvature.TubeFluxEstimate
import RemovableSingularityLean.OneSidedCurvature.WeightTilt
import RemovableSingularityLean.OneSidedCurvature.HigherWindowVariation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Combining the two tested divergence inequalities

§4. Subtract β times the height identity tested
with ψ/H from the logarithmic tilt majorant. Both densities have
zero integral. The resulting bound is uniform in η and τ.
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

theorem tube_log_height {L l Λ : ℝ} (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 ≤ L)
    {J₁ : ℝ} (hJ₁ : 0 < J₁) {p : ℝ} (hp : 0 < p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₁ →
    ∀ {S U W : Set E3} {N : E3 → E3} {e : E3} {w ψ : E3 → ℝ} {η τ : ℝ},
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
      HasCompactSupport ((S ∩ W).domRestrict ψ) → (∃ K, LipschitzOnWith K ψ (S ∩ W)) →
      (∀ y ∈ S ∩ W, 0 ≤ ψ y) →
      ∃ J : E3 → ℝ, IntegrableOn J (S ∩ W) μ ∧ (∫ y in S ∩ W, J y ∂μ) = 0 ∧
        ∀ᵐ y ∂(μ).restrict (S ∩ W),
          let s := tubeLogSquare F e w N τ
          let a := (2 * s y)⁻¹ • gapBaseGradient S s y
          let V := gapBaseGradient S ψ y
          let H := h y + τ
          let f := tubeTilt S e w y
          let b := η • a - ((p + η) / H) • gapBaseGradient S h y
          joP F (y,N y) b V - C * (1 + f ^ 2 / H) * ‖V‖ +
            ψ y * (c * (f / H) ^ 2 - l / 4 * ‖b‖ ^ 2 - C * (1 + d y ^ 2)) ≤ J y := by
  obtain ⟨K,hK,hwk⟩ := tube_log_weak_uniform hl hL hJ₁
  obtain ⟨A,hA,hq⟩ := tube_flux_estimate_uniform hl hJ₁
  obtain ⟨R,hR,hr⟩ := tube_div_bound_uniform hl hL hJ₁
  let c := min ((l / 2) ^ 2 / 2) ((l / 2) / Λ) / Λ
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨ξ,hξ,ha⟩ := tube_height_absorb hl hp hc hR hA hK
  obtain ⟨C,hC,hlog⟩ := hwk hξ
  obtain ⟨E,hE,hbound⟩ := ha hC
  refine ⟨p * c / 4,E,by positivity,hE,?_⟩
  intro F hb hh hf hell hjoint
    S U W N e w ψ η τ h N₀ d ho hu he hw hd hm href hs hstat hsu hfoot hη hτ hH
    hW hkW hWU hN hn hk hlip hψ
  have hb' (x) (hx : x ∈ B) n hn := (hb x hx n hn).1
  let H := fun x => h x + τ
  let u := fun x => ψ x / H x
  let Y := fun x => tubeFlux (F x) ‖gradient h x‖ (N₀ x) (N x)
  let d₀ := fun x => firstVariationDensity F (tubeDirection F h) x (N x)
  let J₀ := fun x => u x * d₀ x + ⟪Y x,gapBaseGradient S u x⟫
  have hB : U ⊆ B := hu.trans (closedBall_subset_ball (by norm_num))
  have hmeas := (higher_window_measure hl hb' hstat hB hW hkW hWU).1
  have hh' (x) (hx : x ∈ S) : ContDiffAt ℝ 1 h x :=
    (tube_height_jet he hw hd hm (hsu hx)).1.of_le (by decide)
  have hpos (x) (hx : x ∈ S) : 0 < h x + τ := add_pos_of_nonneg_of_pos (hH x hx).1 hτ
  obtain ⟨hk',hlip',hgrad⟩ := tube_height_test hs hW hN hn hk hlip hh' hpos
  have hi : IntegrableOn J₀ (S ∩ W) μ ∧ (∫ x in S ∩ W, J₀ x ∂μ) = 0 :=
    tube_height_weak hl hL hb' hh hf ho hu he hw hd hm href hs hstat hsu hfoot hτ hH
      hW hkW hWU hN hn hk' hlip'
  obtain ⟨J,hJ,hzero,hj⟩ := hlog hb' hh hf hell hjoint ho hu he hw hd hm href hs hstat hsu hfoot hη hτ hH
    hW hkW hWU hN hn hk hlip hψ
  refine ⟨fun y => J y - (p + η) * J₀ y,hJ.sub (hi.1.const_mul _),?_,?_⟩
  · rw [integral_sub hJ (hi.1.const_mul _),integral_const_mul,hi.2,hzero,mul_zero,sub_zero]
  obtain ⟨_,ht,_,hg⟩ := weight_tilt hs he (fun x hx => hw x (hsu hx))
    (fun x hx => hd x (hsu hx)) 0
  filter_upwards [ae_restrict_mem hmeas,hgrad,hj] with x hx hgrad' hj'
  have hxU := hsu hx.1
  have hxB := hB hxU
  have hreg (z) (hz : z ≠ 0) : ContDiffAt ℝ 2 (F x) z :=
    ((hf x hxB z hz).comp (f := fun a => (x,a)) z
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by decide)
  obtain ⟨g,hg',hgN⟩ := tube_tilt_orient hs hW hN hn x hx
  have heq : N x = gapLocalNormal g x := hgN.self_of_nhdsWithin hx.1
  have hco : c * tubeTilt S e w x ^ 2 ≤ ⟪Y x,gapBaseGradient S h x⟫ := by
    unfold Y
    rw [heq]
    exact (tube_flux_coercive hl (hh x hxB) hreg (hb x hxB) (hell x hxB)
      hs hx.1 hg' he ((hh' x hx.1).differentiableAt one_ne_zero)).2.2
  have hest : ‖Y x - (toDual ℝ E3).symm (joP F (x,N x) (gapBaseGradient S h x))‖ ≤
      A * tubeTilt S e w x ^ 2 := by
    unfold Y
    rw [heq]
    exact hq hb' hh hf hjoint hs hx.1 (hu hxU) hg' he (hw x hxU) (hd x hxU)
  have hden : d₀ x ≤ R * (tubeTilt S e w x + H x) := by
    refine (le_abs_self _).trans ((hr hb' hh hf hjoint ho hu he hw hd hm href hs hx.1 hxU
      (hfoot x hx.1) (hn x hx)).trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hR.le))
    rw [abs_of_nonneg (hH x hx.1).1]
    exact le_add_of_nonneg_right hτ.le
  have hG : ‖gapBaseGradient S h x‖ ≤ 2 * tubeTilt S e w x := by simpa [h] using hg x hx.1
  dsimp only [J₀]
  rw [show gapBaseGradient S u x = _ from hgrad']
  exact hbound hη (ht x hx.1).1 (hpos x hx.1) (hψ x hx) hG hden hco hest hj'


end RemovableSingularityLean.OneSidedCurvature
