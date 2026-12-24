/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeBallCount
public import RemovableSingularityLean.OneSidedCurvature.TubeRayMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Intrinsic tube estimate for the selected centers

§4, w:tube. Select one family of centers at each
height scale. The same family works at every admissible enlargement
factor. The outer energy only sees points of height less than 4t.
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

private theorem tube_ball_absorb {c a b u : ℝ} {N Z : ℝ≥0∞}
    (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 1 ≤ u) (hn : N * E c ≤ Z) :
    N * E a + E (b * u) * Z ≤ E ((a / c + b) * u) * Z := by
  have hu' := zero_le_one.trans hu
  have h : N * E a ≤ E (a / c * u) * Z := by
    refine le_trans ?_ (mul_le_mul_right hn _)
    rw [mul_left_comm,← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    rw [mul_right_comm,div_mul_cancel₀ _ hc.ne']
    exact le_mul_of_one_le_right ha hu
  rw [add_mul (a / c),ENNReal.ofReal_add (by positivity) (by positivity),add_mul]
  exact add_le_add h le_rfl

theorem tube_ball_mass_uniform {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    ∃ C A₀ : ℝ, 0 < C ∧ 0 < A₀ ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
    ∀ {S U V₁ V₂ : Set E3} {e : E3} {w : E3 → ℝ} {τ η t : ℝ},
      let h := graphHeight e w
      let H := fun x => h x + τ
      let f := tubeTilt S e w
      let D := tubeDefect S (leafNormal h) (tubeReference e w)
      let A := {x ∈ S ∩ V₁ | H x < 2 * t ∧ δ ≤ f x}
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      embedded_surface S → proper_in S U → stationary F S U →
      t ∈ Ioc (0 : ℝ) (1 / 8) → 6 * L ^ 2 * t ^ 2 ≤ 1 / 8 → η ∈ Ioo (0 : ℝ) 1 →
      IsCompact (closure V₁) → cthickening t V₁ ⊆ V₂ → V₂ ⊆ U →
      cthickening t V₁ ⊆ ball 0 (1 / 4) →
      ∃ Z : Set E3, Z.Finite ∧ Z ⊆ A ∧
        (∀ x ∈ A, ∃ z ∈ Z, intrinsicEDist S z x < E (2 * t)) ∧
        ∀ R : ℝ, 2 ≤ R → η * Real.log R ≤ 1 → A₀ * (R * t) ^ 2 ≤ 1 / 8 →
          cthickening (R * t) V₁ ⊆ V₂ →
          let V := {y ∈ S | ∃ z ∈ Z, intrinsicEDist S z y < E (R * t)}
          (∫⁻ y in V, if H y < 2 * t then (1 : ℝ≥0∞) else 0 ∂μ) ≤
            E ((R * t) ^ 2) * (E (C * (1 + Real.log R)) *
              ∫⁻ y in S ∩ V₂, tubeRayEnergy H f D t η y ∂μ) := by
  obtain ⟨c,hc,hcount⟩ := tube_ball_count_uniform hl hL hJ₀ hδ
  obtain ⟨A₀,hA₀,hray⟩ := tube_ray_mass (L := L) hl hJ₀
  have harea := svAreaFactor_pos
  refine ⟨svAreaFactor * (8 * Real.pi) / c + (4 + 1024 * Real.exp 1),A₀,
    by positivity,hA₀,?_⟩
  intro F hb hh hf hell hjoint
    S U V₁ V₂ e w τ η t h H f D A ho hu he hw hd hm hs hp hstat ht hsmall hη hk hth hv hball
  obtain ⟨Z,hz,ha,hcov,hn⟩ := hcount hb hh hf hell hjoint (τ := τ) ho he hw hd hm hs hp hstat ht hsmall hη
    hk hth hv hball
  refine ⟨Z,hz,ha,hcov,?_⟩
  intro R hR hηR hA hth' V
  have hsub : Z ⊆ S ∩ V₁ := fun _ hz' => (ha hz').1
  refine (hray hb hh hf hell hjoint (τ := τ) ho hu he hw hd hm hs hp hstat ht.1 hR hη hηR hA hk hth' hv hz
    hsub).trans ?_
  rw [← ENNReal.ofReal_mul harea.le]
  exact mul_le_mul_right (tube_ball_absorb hc (by positivity) (by positivity)
    (le_add_of_nonneg_right (Real.log_nonneg (one_le_two.trans hR))) hn) _


/-- Specialization to one integrand by compactness. -/
theorem tube_ball_mass {F : E3 → E3 → ℝ} {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
      l * ‖u‖ ^ 2 ≤ joP F (y,n) u u)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    ∃ C A₀ : ℝ, 0 < C ∧ 0 < A₀ ∧ ∀ {S U V₁ V₂ : Set E3} {e : E3} {w : E3 → ℝ} {τ η t : ℝ},
      let h := graphHeight e w
      let H := fun x => h x + τ
      let f := tubeTilt S e w
      let D := tubeDefect S (leafNormal h) (tubeReference e w)
      let A := {x ∈ S ∩ V₁ | H x < 2 * t ∧ δ ≤ f x}
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      embedded_surface S → proper_in S U → stationary F S U →
      t ∈ Ioc (0 : ℝ) (1 / 8) → 6 * L ^ 2 * t ^ 2 ≤ 1 / 8 → η ∈ Ioo (0 : ℝ) 1 →
      IsCompact (closure V₁) → cthickening t V₁ ⊆ V₂ → V₂ ⊆ U →
      cthickening t V₁ ⊆ ball 0 (1 / 4) →
      ∃ Z : Set E3, Z.Finite ∧ Z ⊆ A ∧
        (∀ x ∈ A, ∃ z ∈ Z, intrinsicEDist S z x < E (2 * t)) ∧
        ∀ R : ℝ, 2 ≤ R → η * Real.log R ≤ 1 → A₀ * (R * t) ^ 2 ≤ 1 / 8 →
          cthickening (R * t) V₁ ⊆ V₂ →
          let V := {y ∈ S | ∃ z ∈ Z, intrinsicEDist S z y < E (R * t)}
          (∫⁻ y in V, if H y < 2 * t then (1 : ℝ≥0∞) else 0 ∂μ) ≤
            E ((R * t) ^ 2) * (E (C * (1 + Real.log R)) *
              ∫⁻ y in S ∩ V₂, tubeRayEnergy H f D t η y ∂μ) := by
  obtain ⟨J₀,hJ₀,hjoint⟩ := tube_chord_bounds_exists hf
  obtain ⟨a,b,ha,hb₀,h⟩ := tube_ball_mass_uniform hl hL hJ₀ hδ
  exact ⟨a,b,ha,hb₀,h hb hh hf hell hjoint⟩

end RemovableSingularityLean.OneSidedCurvature
