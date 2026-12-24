/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeEnergyIntegral
public import RemovableSingularityLean.OneSidedCurvature.TubeAffSurface
import RemovableSingularityLean.OneSidedCurvature.TubeTiltIntegral
import RemovableSingularityLean.OneSidedCurvature.TubeProductJet
import RemovableSingularityLean.OneSidedCurvature.TubeProductLip
import RemovableSingularityLean.OneSidedCurvature.HigherWindowVariation
import RemovableSingularityLean.LocalGeometry.SVCover
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Curvature defect estimate on an oriented window

§4. Test stability on the tilt multiplied by the
cutoff and test each projected component equation on that component
multiplied by the square of the cutoff. The relative product rules
hold on one set of full area.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

theorem tube_energy_window_bound {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
    ∀ {S U W : Set E3} {e : E3} {w ζ : E3 → ℝ} {N : E3 → E3},
      let h := graphHeight e w
      let f := tubeTilt S e w
      let d := tubeDefect S (leafNormal h) (tubeReference e w)
      let V := fun y => ζ y ^ 2 * d y ^ 2
      let H := fun y => (ζ y ^ 2 + ‖gapBaseGradient S ζ y‖ ^ 2) * (f y ^ 2 + h y ^ 2)
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e)) →
      (∀ z ∈ U, ‖D w (z - ⟪e,z⟫ • e)‖ ≤ 1) →
      (∀ z ∈ U, ‖D (D w) (z - ⟪e,z⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → S ⊆ U →
      stationary F S U → stable F S U →
      IsOpen W → IsCompact (closure W) → closure W ⊆ U →
      ContinuousOn N (S ∩ W) → (∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
      (∀ y ∈ S ∩ W, y + (-h y) • e ∈ U) →
      HasCompactSupport ((S ∩ W).domRestrict ζ) → (∃ K, LipschitzOnWith K ζ (S ∩ W)) →
      IntegrableOn V (S ∩ W) μ ∧ IntegrableOn H (S ∩ W) μ ∧
        (∫ y in S ∩ W, V y ∂μ) ≤ B₀ * (∫ y in S ∩ W, H y ∂μ) := by
  obtain ⟨C,hC,hweak⟩ := tube_aff_surface_uniform hl hL hJ₀
  obtain ⟨c,hc,hangle⟩ := tube_energy_data hl hL hJ₀
  let B₀ := J₀ + l + 2 * (18 * C ^ 2 / c + 3 * C * (6 * L + 2))
  refine ⟨B₀ / (c/2),by unfold B₀; positivity,?_⟩
  intro F hb hh hf hell hjet
    S U W e w ζ N h f d V H ho hu he hw hd hm href hs hSU hstat hstable hW hkW hWU
    hN hn hfoot hk hLip
  let M := S ∩ W
  have hsub : W ⊆ U := subset_closure.trans hWU
  have hB : U ⊆ B := hu.trans (closedBall_subset_ball (by norm_num))
  obtain ⟨hmeas,_⟩ := higher_window_measure hl hb hstat hB hW hkW hWU
  obtain ⟨E,hdata,_⟩ := higher_window_fields hl hb hh hf hs
    (massStationary.of_open ho hSU hstat) hW (hsub.trans hB) hN hn
  have hstab := fun {u : E3 → ℝ} => higher_window_lipschitz (u := u) hl hb hh hf
    hs hstat hB hW hkW hWU hN hn hdata hstable
  have hi : IntegrableOn (fun y => ‖gapBaseGradient S ζ y‖ ^ 2 + ζ y ^ 2) M μ := by
    refine (hstab hk hLip).2.2.2.congr ?_
    filter_upwards [ae_restrict_mem hmeas] with y hy
    rw [higher_window_gradient hs hW hy (hn y hy)]
  obtain ⟨hV,hH⟩ := tube_tilt_integral hs hSU he hw hd hmeas hW hk hLip hi
  refine ⟨hV,hH,?_⟩
  let v := fun i => tubeComponent e (b₃ i) w N
  let J := fun i y => tubeAffTest F e (b₃ i) w M N E y (svJet M N (ζ ^ 2 * v i) y)
  let Q := fun y => svQuadratic F M N E (y,svJet M N (ζ * f) y)
  have hcov := sv_cover hs hW hN hn
  have hloc (i : Fin 3) := tube_tilt_lip hs hW hN hn he
    (fun z hz => hw z (hsub hz.2)) (b₃ i)
  have ht (i : Fin 3) := hweak hb hh hf hjet ho hu he ((b₃).orthonormal.1 i) hw hd hm href hs hstat
    hW hsub hN hn hdata hmeas hfoot
  have hJ (i) : IntegrableOn (J i) M μ ∧ (∫ y in M, J i y ∂μ) = 0 := by
    obtain ⟨hk',hl'⟩ := (tube_product_lip hk hLip (hloc i).1).2
    exact (ht i).2 _ hk' hl'
  obtain ⟨hk',hl'⟩ := (tube_product_lip hk hLip (hloc 0).2).1
  obtain ⟨hQ,hpos,_⟩ := hstab hk' hl'
  refine tube_energy_integrate (Q := Q) (C := B₀) hc hV hH hQ hpos hJ ?_
  have hprod := tube_product_jet hcov hLip (hloc 0).2
  have hsq (i) := tube_square_product_jet hcov hLip (hloc i).1
  filter_upwards [ae_restrict_mem hmeas,hprod,ae_all_iff.mpr hsq] with y hy hprod' hsq'
  have hyU := hsub hy.2
  have hangle' := hangle hb hh hf hell hjet ho hu he hw hd hm href hs hstat hW hsub hN hn y hy (hfoot y hy)
  have hreg := hf y (hB hyU) _ (norm_ne_zero_iff.mp ((hn y hy).1.trans_ne one_ne_zero))
  exact tube_energy_at (ζ := ζ) (w := w) (e := e) (N := N)
    hC hL hc hl hJ₀.le E hs hW hy (hn y hy) hreg hangle' (fun i => (ht i).1 y hy)
    hprod' hsq' (tube_energy_upper hf hjet y (hu hyU) _ (hn y hy).1 _)

end RemovableSingularityLean.OneSidedCurvature
