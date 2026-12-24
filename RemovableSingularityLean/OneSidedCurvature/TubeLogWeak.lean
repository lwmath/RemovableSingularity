/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeLogAt
public import RemovableSingularityLean.OneSidedCurvature.TubeLogLip
public import RemovableSingularityLean.OneSidedCurvature.TubeAffSurface
import RemovableSingularityLean.OneSidedCurvature.TubeProductJet
import RemovableSingularityLean.OneSidedCurvature.TubeProductLip
import RemovableSingularityLean.OneSidedCurvature.HigherWindowShape
import RemovableSingularityLean.OneSidedCurvature.HigherWindowVariation
import RemovableSingularityLean.OneSidedCurvature.HigherLipJet
import RemovableSingularityLean.LocalGeometry.SVCover
import Mathlib.Tactic.NormNum

/-!
# Weak logarithmic tilt estimate on a window

§4. Combine three compactly supported tests of the
component equations. Use an integrable density with zero integral
as a majorant, keeping the gradient error uniform in ξ. This form
allows direct addition of the height equation on the same window.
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

theorem tube_log_weak_uniform {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ {ξ : ℝ}, 0 < ξ →
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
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
          η * joP F (y,N y) a V - B₁ * η * ‖V‖ -
            ψ y * (ξ * η ^ 2 * ‖a‖ ^ 2 + C * (1 + d y ^ 2)) ≤ J y := by
  obtain ⟨C₀,hC₀,hweak⟩ := tube_aff_surface_uniform hl hL hJ₀
  obtain ⟨B₁,hB,h⟩ := tube_log_at hl hL hJ₀ hC₀
  refine ⟨B₁,hB,?_⟩
  intro ξ hξ
  obtain ⟨C,hC,hat⟩ := h hξ
  refine ⟨C,hC,?_⟩
  intro F hb hh hf hell hchord
    S U W N e w ψ η τ h N₀ d ho hu he hw hd hm href hs hstat hsu hfoot hη hτ hH
    hW hkW hWU hN hn hk hlip hψ
  let M := S ∩ W
  have hsub : W ⊆ U := subset_closure.trans hWU
  have hball : U ⊆ B := hu.trans (closedBall_subset_ball (by norm_num))
  obtain ⟨hmeas,_⟩ := higher_window_measure hl hb hstat hball hW hkW hWU
  obtain ⟨E,hdata,_⟩ := higher_window_fields hl hb hh hf hs
    (massStationary.of_open ho hsu hstat) hW (hsub.trans hball) hN hn
  have ht (i : Fin 3) := hweak hb hh hf hchord ho hu he ((b₃).orthonormal.1 i) hw hd hm href hs hstat
    hW hsub hN hn hdata hmeas (fun y hy => hfoot y hy.1)
  have hp (x) (hx : x ∈ S) : 0 < h x + τ := add_pos_of_nonneg_of_pos (hH x hx).1 hτ
  have hloc (i : Fin 3) := (tube_log_lip hl hL hh hf hell ho hu he hw hd hm hs hsu hW hN hn
    hp 0 η (b₃ i)).2.1
  let s := tubeLogSquare F e w N τ
  let m := fun i y => tubeLogComponent F e (b₃ i) w N y / s y
  let J := fun i y => tubeAffTest F e (b₃ i) w M N E y (svJet M N (ψ * m i) y)
  have hJ (i) : IntegrableOn (J i) M μ ∧ (∫ y in M, J i y ∂μ) = 0 := by
    obtain ⟨hk',hl'⟩ := (tube_product_lip hk hlip (hloc i)).1
    exact (ht i).2 _ hk' hl'
  have hi : ∀ i ∈ Finset.univ, Integrable (J i) ((μ).restrict M) := fun i _ => (hJ i).1
  refine ⟨fun y => η * ∑ i, J i y,(integrable_finsetSum _ hi).const_mul η,?_,?_⟩
  · rw [integral_const_mul,integral_finsetSum _ hi,Finset.sum_eq_zero (fun i _ => (hJ i).2),mul_zero]
  have hcov := sv_cover hs hW hN hn
  have hprod (i) := tube_product_jet hcov hlip (hloc i)
  filter_upwards [ae_restrict_mem hmeas,ae_all_iff.mpr hprod] with y hy hprod'
  have hj : gapBaseGradient S ψ y = (svJet M N ψ y).2 :=
    congrArg Prod.snd (higher_lip_jet hs hW hy (hn y hy) ψ)
  dsimp only
  rw [hj]
  exact hat hb hh hf hell hchord ho hu he hw hd hm href hs hstat hsu hy (hfoot y hy.1) hη
    (hH y hy.1).1 hτ (hH y hy.1).2 hW hN hn E ψ (hdata y hy).2.2.2.1
    (hψ y hy) (fun i => (ht i).1 y hy) hprod'

/-- Specialization to one integrand by compactness. -/
theorem tube_log_weak {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
      l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) :
    ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ {ξ : ℝ}, 0 < ξ →
    ∃ C : ℝ, 0 < C ∧ ∀ {S U W : Set E3} {N : E3 → E3} {e : E3} {w ψ : E3 → ℝ} {η τ : ℝ},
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
          η * joP F (y,N y) a V - B₁ * η * ‖V‖ -
            ψ y * (ξ * η ^ 2 * ‖a‖ ^ 2 + C * (1 + d y ^ 2)) ≤ J y := by
  obtain ⟨J₀,hJ₀,hchord⟩ := tube_chord_bounds_exists hf
  obtain ⟨K,hK,h⟩ := tube_log_weak_uniform hl hL hJ₀
  refine ⟨K,hK,?_⟩
  intro ξ hξ
  obtain ⟨C,hC,hbound⟩ := h hξ
  exact ⟨C,hC,hbound hb hh hf hell hchord⟩

end RemovableSingularityLean.OneSidedCurvature
