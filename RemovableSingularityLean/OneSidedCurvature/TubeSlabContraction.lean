/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSlabArea
public import RemovableSingularityLean.OneSidedCurvature.TubeSlabCharts
public import RemovableSingularityLean.OneSidedCurvature.TubeSlabRemainder
import RemovableSingularityLean.OneSidedCurvature.TubeSlabStop
import RemovableSingularityLean.OneSidedCurvature.TubeSlabEmpty
import RemovableSingularityLean.OneSidedCurvature.WeightTilt
import RemovableSingularityLean.RemovalCriteria.WhiteLift
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Contraction after removing the whole graphs

§4, (w:con). Remove the sections of tilt below 1/8.
Their inverse speed is at most two. The same choice of constants
also gives exhaustion at the last step. The compact window contains
the intrinsic t-neighborhood of the part over the smaller disk.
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
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_slab_contraction_scale {L l Λ : ℝ} (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ C c : ℝ, 0 < C ∧ c ∈ Ioc (0 : ℝ) (1 / 8) ∧
      ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
      ∀ {i : Plane →ₗᵢ[ℝ] E3} {p q₀ : Plane} {R ρ : ℝ} {S U : Set E3} {e : E3} {w : E3 → ℝ} {K : Set E3} {t ε : ℝ},
      let h := graphHeight e w
      let f := tubeTilt S e w
      let P := i.toContinuousLinearMap.adjoint
      let D := ball p R
      let G := {y ∈ S | f y < 1 / 8}
      (∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) →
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
      IsCompact K → t ∈ Ioc (0 : ℝ) c → ε ≤ t →
      cthickening (10 * t) K ⊆ U → cthickening t K ⊆ ball 0 (1 / 4) →
      t ≤ R → t ≤ ρ → D ⊆ ball q₀ ρ →
      (∀ q ∈ S, P q ∈ D → ∀ y ∈ S, intrinsicEDist S q y < E t → y ∈ K) →
      let T := {x ∈ S | P x ∈ D} \ tubeSlabWhole G P D
      μ T ≤ E (C * ρ ^ 2 * ε ^ 2 / t ^ 4) * μ S ∧
        (E (C * ε ^ 2 / t ^ 4) * μ S < 1 → T = ∅) := by
  have hδ : (1 / 8 : ℝ) ∈ Ioc (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨A,a,hA,ha,harea⟩ := tube_slab_area hΛ hl hL hJ₀ hδ
  obtain ⟨H,b,hH,hb',hempty⟩ := tube_slab_empty hΛ hl hL hJ₀ hδ
  obtain ⟨B₀,hB,hrem⟩ := tube_slab_remainder_scale
  let C := max (B₀ * A) H
  refine ⟨C,min a b,lt_of_lt_of_le hH (le_max_right _ _),
    ⟨lt_min ha.1 hb'.1,(min_le_left _ _).trans ha.2⟩,?_⟩
  intro F hb hh hf hell hjoint
    i p q₀ R ρ S U e w K t ε h f P D G hi ho hu he hw hd hm href hs hp hstat hstable hor
    hfoot hε hheight hk ht hεt hth hball hR htρ hD hbuf T
  have ht' := ht.1
  have hta : t ≤ a := ht.2.trans (min_le_left _ _)
  have htb : t ≤ b := ht.2.trans (min_le_right _ _)
  let Z := {x ∈ S ∩ K | 1 / 8 ≤ f x}
  let J := {y ∈ S | ∃ z ∈ Z, intrinsicEDist S z y < E t}
  let V := {y ∈ S | ∃ z ∈ Z, intrinsicEDist S z y < E (6 * t)}
  have hgs : G ⊆ S := fun _ h => h.1
  have hw' := fun x hx => hw x (hp.1 hx)
  have hd' := fun x hx => hd x (hp.1 hx)
  obtain ⟨hloc,hreg,hchart⟩ := tube_slab_charts hs he hi hw' hd'
  have hk' : IsCompact (S ∩ K) := hp.isCompact_inter hk ((self_subset_cthickening _).trans hth)
  have hlift (q) (hq : q ∈ S) (hq' : P q ∈ D) (hno : q ∉ J) :
      ∃ g : Plane → E3, g (P q) = q ∧ ContinuousOn g (ball (P q) (t / 4)) ∧
        ∀ y ∈ ball (P q) (t / 4), g y ∈ G ∧ P (g y) = y := by
    refine hchart hq hk' inter_subset_left ht' ?_
    intro y hy hy'
    have hmem : y ∈ S ∩ K := ⟨hy,hbuf q hq hq' y hy hy'⟩
    refine ⟨hmem,hy,lt_of_not_ge fun hge => hno ⟨hq,y,⟨hmem,hge⟩,?_⟩⟩
    rw [intrinsicEDist_comm]
    exact hy'
  constructor
  · have hmg : MeasurableSet G := by
      have hf' : Measurable (fun y : S => f y) :=
        (continuousOn_iff_continuous_domRestrict.mp (weight_tilt hs he hw' hd' 0).1).measurable
      have heq : G = ((↑) : S → E3) '' {y : S | f y < 1 / 8} := by
        ext y
        exact ⟨fun h => ⟨⟨y,h.1⟩,h.2,rfl⟩,by rintro ⟨w,hw,rfl⟩; exact ⟨w.property,hw⟩⟩
      rw [heq]
      exact (measurableSet_gap_surface hs).subtype_image (measurableSet_lt hf' measurable_const)
    have h₁ : μ T ≤ E (B₀ * ρ ^ 2 / t ^ 2) * μ V :=
      hrem (Z := Z) hs hmg (white_projection_lipschitz i) hloc hreg hgs
        ⟨ht',htρ⟩ hR hD hlift
    have h₂ : μ V ≤ E (A * ε ^ 2 / t ^ 2) * μ S :=
      harea hb hh hf hell hjoint ho hu he hw hd hm href hs hp hstat hstable hor hfoot hε hheight hk
        ⟨ht',hta⟩ hεt hth hball
    refine h₁.trans ((mul_le_mul_right h₂ _).trans ?_)
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    rw [show B₀ * ρ ^ 2 / t ^ 2 * (A * ε ^ 2 / t ^ 2) = B₀ * A * ρ ^ 2 * ε ^ 2 / t ^ 4 by
      field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ρ)) (sq_nonneg ε)) (by positivity)
  · intro hsmall
    have hlt : E (H * ε ^ 2 / t ^ 4) * μ S < 1 :=
      lt_of_le_of_lt (mul_le_mul_left (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (by positivity))) _) hsmall
    have hz := hempty hb hh hf hell hjoint ho hu he hw hd hm href hs hp hstat hstable hor hfoot hε hheight hk
      ⟨ht',htb⟩ hεt ((cthickening_mono (by linarith only [ht'] : 3 * t ≤ 10 * t) K).trans hth)
      hball hlt
    have hno (x) : x ∉ J := by
      rintro ⟨_,z,hz',_⟩
      exact (hz z hz'.1).not_ge hz'.2
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨⟨hx,hpx⟩,hnot⟩
    rcases tube_slab_stop hloc hgs ht' hx (hno x) hpx hlift with hwhole | hstop
    · exact hnot ⟨hpx,hwhole⟩
    · obtain ⟨_,u,_,_,_,_,z,_,hz'⟩ := hstop
      exact hno (u z) hz'


theorem tube_slab_contraction {F : E3 → E3 → ℝ} {L l Λ : ℝ} (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 ≤ L)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
      l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) :
    ∃ C c : ℝ, 0 < C ∧ c ∈ Ioc (0 : ℝ) (1 / 8) ∧
    ∀ {i : Plane →ₗᵢ[ℝ] E3} {p : Plane} {R : ℝ} {S U : Set E3} {e : E3} {w : E3 → ℝ} {K : Set E3} {t ε : ℝ},
      let h := graphHeight e w
      let f := tubeTilt S e w
      let P := i.toContinuousLinearMap.adjoint
      let D := ball p R
      let G := {y ∈ S | f y < 1 / 8}
      (∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) →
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
      IsCompact K → t ∈ Ioc (0 : ℝ) c → ε ≤ t →
      cthickening (10 * t) K ⊆ U → cthickening t K ⊆ ball 0 (1 / 4) →
      t ≤ R → D ⊆ ball 0 1 →
      (∀ q ∈ S, P q ∈ D → ∀ y ∈ S, intrinsicEDist S q y < E t → y ∈ K) →
      let T := {x ∈ S | P x ∈ D} \ tubeSlabWhole G P D
      μ T ≤ E (C * ε ^ 2 / t ^ 4) * μ S ∧
        (E (C * ε ^ 2 / t ^ 4) * μ S < 1 → T = ∅) := by
  obtain ⟨J₀,hJ₀,hjoint⟩ := tube_chord_bounds_exists hf
  obtain ⟨C,c,hC,hc,hscale⟩ := tube_slab_contraction_scale hΛ hl hL hJ₀
  refine ⟨C,c,hC,hc,?_⟩
  intro i p R S U e w K t ε h f P D G hi ho hu he hw hd hm href hs hp hstat hstable hor
    hfoot hε hheight hk ht hεt hth hball hR hD hbuf T
  have ht₁ := ht.2.trans (hc.2.trans (by norm_num : (1 / 8 : ℝ) ≤ 1))
  simpa only [one_pow,mul_one] using hscale hb hh hf hell hjoint hi ho hu he hw hd hm href hs hp hstat hstable
    hor hfoot hε hheight hk ht hεt hth hball hR ht₁ hD hbuf


end RemovableSingularityLean.OneSidedCurvature
