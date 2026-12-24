/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeHeightLip
public import RemovableSingularityLean.OneSidedCurvature.TubeWeakDiv
import RemovableSingularityLean.OneSidedCurvature.TubeDivBound
import RemovableSingularityLean.OneSidedCurvature.TubeFluxSize
import RemovableSingularityLean.OneSidedCurvature.TubeHeightJet
import RemovableSingularityLean.OneSidedCurvature.TubeReferenceDiv
import RemovableSingularityLean.OneSidedCurvature.TubeTiltLip
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Height divergence for relative Lipschitz tests

§4. Extend the prescribed normal measurably off the window.
Euler's identity makes the height flux tangent, so the scalar derivative
in the first variation pairs with the tangential gradient. Uniform bounds
on the flux and divergence allow passage to compact Lipschitz tests.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "μ" => surfaceMeasure E3
local notation "B" => ball (0 : E3) 1

private theorem tube_height_orthogonal {G : E3 → ℝ} {n : E3}
    (hh : ∀ (z : E3) (t : ℝ), G (t • z) = |t| * G z)
    (hd : DifferentiableAt ℝ G n) (r : ℝ) (N : E3) : ⟪tubeFlux G r N n,n⟫ = 0 := by
  have he : ⟪gradient G n,n⟫ = G n := by
    rw [inner_gradient_left]
    have h := hd.hasFDerivAt.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_id' (1 : ℝ))
    rw [one_smul] at h
    apply h
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    rw [hh,abs_of_pos ht,smul_eq_mul]
  rw [tubeFlux,real_inner_smul_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,he]
  ring

theorem tube_height_weak {F : E3 → E3 → ℝ} {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    {S U W : Set E3} {N : E3 → E3} {e : E3} {w ψ : E3 → ℝ} {τ : ℝ} :
    let h := graphHeight e w
    IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
    (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
    (∀ y ∈ U, ‖D w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
    (∀ y ∈ U, ‖D (D w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
    stationary F {y ∈ U | h y = 0} U → embedded_surface S → stationary F S U →
    S ⊆ U → (∀ x ∈ S, x + (-h x) • e ∈ U) →
    0 < τ → (∀ x ∈ S, 0 ≤ h x ∧ h x + τ ≤ 1) →
    IsOpen W → IsCompact (closure W) → closure W ⊆ U →
    ContinuousOn N (S ∩ W) → (∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
    HasCompactSupport ((S ∩ W).domRestrict ψ) → (∃ K, LipschitzOnWith K ψ (S ∩ W)) →
    let Y := fun x => tubeFlux (F x) ‖gradient h x‖ (leafNormal h x) (N x)
    let d := fun x => firstVariationDensity F (tubeDirection F h) x (N x)
    let J := fun x => ψ x * d x + ⟪Y x,gapBaseGradient S ψ x⟫
    IntegrableOn J (S ∩ W) μ ∧ (∫ x in S ∩ W, J x ∂μ) = 0 := by
  classical
  intro h ho hu he hw hd hm href hs hstat hsu hfoot hτ hH hW hkW hWU hN hn hk hlip Y d J
  have hB : U ⊆ B := hu.trans (closedBall_subset_ball (by norm_num))
  have hf' (x) (hx : x ∈ B) z (hz : z ≠ 0) : ContDiffAt ℝ 2 (Function.uncurry F) (x,z) :=
    (hf x hx z hz).of_le (by norm_num)
  have hreg (x) (hx : x ∈ W) : ContDiffAt ℝ 1 (tubeDirection F h) x := by
    have hu' := hWU (subset_closure hx)
    obtain ⟨hr,hv,_⟩ := tube_height_jet he hw hd hm hu'
    exact (tube_direction_regular hl hb hf' (hB hu') hr
      (norm_pos_iff.mp (zero_lt_one.trans_le hv.1))).2.2
  obtain ⟨hmeas,hfin⟩ := higher_window_measure hl hb hstat hB hW hkW hWU
  obtain ⟨C,hC,hdiv⟩ := tube_div_bound hl hb hh hf hL
  obtain ⟨A,hA,hsize⟩ := tube_flux_size hl hb hh hf
  have hor := tube_tilt_orient hs hW hN hn
  refine tube_height_lip (d := d) (Y := Y) (C := max (2 * C) A) hs hW hmeas hfin hN hn
    ?_ ?_ hk hlip
  · intro x hx
    have hw' (y) (hy : y ∈ S) := hw y (hsu hy)
    have hd' (y) (hy : y ∈ S) := hd y (hsu hy)
    have htilt := ((weight_tilt hs he hw' hd' τ).2.1 x hx.1).2
    have h₀ := hdiv ho hu he hw hd hm href hs hx.1 (hsu hx.1) (hfoot x hx.1) (hn x hx)
    obtain ⟨g,hg,hg'⟩ := hor x hx
    refine ⟨h₀.trans (le_max_of_le_left ?_),le_max_of_le_right ?_⟩
    · obtain ⟨hpos,hup⟩ := hH x hx.1
      rw [abs_of_nonneg hpos,mul_comm 2 C]
      exact mul_le_mul_of_nonneg_left (by linarith only [htilt,hup,hτ]) hC.le
    unfold Y
    rw [hg'.self_of_nhdsWithin hx.1]
    exact (hsize hs hx.1 (hu (hsu hx.1)) hg he hw' hd').trans
      (mul_le_of_le_one_right hA.le htilt)
  intro φ hc ht
  obtain ⟨m,hm',_,hmn⟩ := exists_measurable_unit_normal hs
  let M := S ∩ W
  let ν := M.piecewise (M.piecewise N (fun _ => 0)) m
  have hν : Measurable ν :=
    (hN.measurable_piecewise (g := fun _ => 0) continuousOn_const hmeas).piecewise hmeas hm'
  have heq : EqOn ν N M := fun y hy => by simp only [ν,piecewise_eq_of_mem _ _ _ hy]
  have hνn (y) (hy : y ∈ S) : euclideanUnitNormal S y (ν y) := by
    by_cases hmem : y ∈ M
    · rw [heq hmem]
      exact hn y hmem
    rw [show ν y = m y from piecewise_eq_of_notMem _ _ _ hmem]
    exact hmn y hy
  obtain ⟨hi,hz⟩ := tube_weak_div hl hb hh hf' hs hstat hB hν hνn hW hkW hWU hreg hc ht
  have heq' : EqOn (fun x => φ x * firstVariationDensity F (tubeDirection F h) x (ν x) +
      D φ x (tubeFlux (F x) ‖gradient h x‖ (leafNormal h x) (ν x)))
      (fun x => φ x * d x + ⟪Y x,gapBaseGradient S φ x⟫) M := by
    intro x hx
    obtain ⟨g,hg,hg'⟩ := hor x hx
    have hu' := hB (hsu hx.1)
    have hfn : DifferentiableAt ℝ (F x) (N x) :=
      ((hf x hu' _ (norm_ne_zero_iff.mp ((hn x hx).1.trans_ne one_ne_zero))).comp
        (f := fun z => (x,z)) (N x) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
          (by decide)
    have ht' : ⟪Y x,gapLocalNormal g x⟫ = 0 := by
      rw [← show N x = gapLocalNormal g x from hg'.self_of_nhdsWithin hx.1]
      exact tube_height_orthogonal (hh x hu') hfn _ _
    dsimp only
    rw [heq hx,higher_gradient_local hs hx.1 hg (hc.differentiable one_ne_zero x),
      inner_sub_right,real_inner_smul_right,ht',mul_zero,sub_zero,real_inner_comm,inner_gradient_left]
  exact ⟨hi.congr_fun heq' hmeas,(setIntegral_congr_fun hmeas heq'.symm).trans hz⟩

end RemovableSingularityLean.OneSidedCurvature
