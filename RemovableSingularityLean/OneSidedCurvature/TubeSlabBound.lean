/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSlabTilt
public import RemovableSingularityLean.OneSidedCurvature.TubeSlabDefect
public import RemovableSingularityLean.OneSidedCurvature.TubeSlabEnergy
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Positivity

/-!
# Control of the low-height energy in a slab

§4. The defect and tilt cutoffs use consecutive
margins. The resulting bound controls the entire density in the
intrinsic tube estimate at scale t, even for zero slab thickness.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

open InnerProductSpace Metric RemovalCriteria
local notation "B" => ball (0 : E3) 1

theorem tube_slab_bound {L l Λ : ℝ} (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
    ∀ {S U : Set E3} {e : E3} {w : E3 → ℝ} {K : Set E3} {t ε : ℝ},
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
      IsCompact K → t ∈ Ioc (0 : ℝ) 1 → cthickening (2 * t) K ⊆ U →
      ∀ η : ℝ, 0 < η →
      (∫⁻ y in S ∩ K, tubeRayEnergy (fun x => h x + 0) f d t η y ∂μ) ≤
        E (C * ε ^ 2 / t ^ 4) * μ S := by
  obtain ⟨a,ha,hD⟩ := tube_slab_defect hl hL hJ₀
  obtain ⟨b,hb₀,hf'⟩ := tube_slab_tilt hΛ hl hL hJ₀
  refine ⟨a * (b + 1) + b,by positivity,?_⟩
  intro F hb hh hf hell hJ
  have hb' (x) (hx : x ∈ B) n hn := (hb x hx n hn).1
  intro S U e w K t ε h f d ho hu he hw hd hm href hs hp hstat hstable hor hfoot hε hheight
    hk ht hth η hη
  have ht₁ := (cthickening_mono (le_mul_of_one_le_left ht.1.le one_le_two) K).trans hth
  have ht₂ : cthickening t (cthickening t K) ⊆ U := by
    rw [two_mul] at hth
    exact (cthickening_cthickening_subset ht.1.le ht.1.le K).trans hth
  have hd' := hD hb' hh hf hell hJ ho hu he hw hd hm href hs hp hstat hstable hor hfoot
    hε hheight hk ht ht₁
  have hl' := hf' hb hh hf hell hJ ho hu he hw hd hm href hs hp hstat hfoot
    hε hheight hk.cthickening ht ht₂
  obtain ⟨hcf,hf₁,_⟩ := weight_tilt hs he
    (fun x hx => hw x (hp.1 hx)) (fun x hx => hd x (hp.1 hx)) 0
  exact tube_slab_energy ((measurableSet_gap_surface hs).inter hk.measurableSet)
    (inter_subset_inter_right S (self_subset_cthickening K)) (hcf.mono inter_subset_left)
    (fun x hx => hf₁ x hx.1) ha hb₀ ht hη hd' hl'


end RemovableSingularityLean.OneSidedCurvature
