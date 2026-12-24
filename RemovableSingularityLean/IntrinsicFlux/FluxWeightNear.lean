/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxStarBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Moving the curvature ball inside the averaging patch

§5. The ball centered at a point of the small cover
has radius four times the covering radius at its center of selection.
The intrinsic Lipschitz bound keeps it large enough for the moving
supremum and small enough for the averaging graph.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open scoped ENNReal NNReal RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3
local notation "D" => intrinsicEDist

variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → ℝ × ℝ → E3 × E3} {T : E3 → ℝ → ℝ}

theorem flux_weight_near {u B : ℝ} (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T) (hu : u ∈ Ioc (0:ℝ) (1/1048576))
    (hpeak : ∀ x ∈ S ∩ V, ∀ b ∈ Ioc (0:ℝ) (1/4), u ∈ Ioc (0:ℝ) (b/2) →
      let s := fluxRadius S P d k
      let M := fluxCurvatureStar S s u x
      M ≤ 4 ∨ E (B * (b * s x * M)^2) ≤
        ∫⁻ y in {y ∈ S | D S x y < E (b * s x)}, E (gapBaseCurvature S y ^ 2) ∂μ)
    {p x : E3} (hp : p ∈ S ∩ V) (hx : x ∈ S ∩ V)
    (hd : D S p x < E (3 * (fluxRadius S P d k p / 1048576))) :
    let s := fluxRadius S P d k
    let r := s p / 1048576
    let M := fluxCurvatureStar S s u x
    0 ≤ M ∧ M^2 ≤ r⁻¹ ^ 2 ∧ (M ≤ 4 ∨ E (B * (4 * r * M)^2) ≤
      ∫⁻ y in {y ∈ S | D S p y < E (16 * r)}, E (gapBaseCurvature S y ^ 2) ∂μ) := by
  intro s r M
  have hpos := (flux_turn_curvature hs hsel).2.1
  have hr : 0 < r := div_pos (hpos p hp).1 (by norm_num)
  have hx' : 0 < s x := (hpos x hx).1
  obtain ⟨hl,hh⟩ := flux_star_bounds hs hsel ⟨hu.1,hu.2.trans (by norm_num)⟩ hx
  obtain ⟨_,_,_,_,_,_,_,hlip,_⟩ := hsel
  have hd' : edist (s p) (s x) < E (3 * r) := (hlip p hp x hx).trans_lt hd
  rw [edist_dist,Real.dist_eq,ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)] at hd'
  obtain ⟨ha,hb⟩ := abs_lt.mp hd'
  have he : s p = 1048576 * r := by unfold r; ring
  have hlo : 16 * r ≤ s x := by linarith only [hb,he,hr]
  have hhi : s x ≤ 2 * 1048576 * r := by linarith only [ha,he,hr]
  refine ⟨hl,pow_le_pow_left₀ hl ?_ 2,?_⟩
  · rw [← one_div,le_div_iff₀ hr,mul_comm]
    have h := mul_le_mul_of_nonneg_right hlo hl
    linarith only [h,hh]
  let b := 4 * r / s x
  have hb' : b ∈ Ioc (0:ℝ) (1/4) :=
    ⟨div_pos (by positivity) hx',(div_le_iff₀ hx').mpr (by linarith only [hlo])⟩
  have hu' : u ∈ Ioc (0:ℝ) (b/2) := by
    refine ⟨hu.1,(le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ((le_div_iff₀ hx').mpr ?_)⟩
    linarith only [mul_le_mul_of_nonneg_right hu.2 hx'.le,hhi]
  rcases hpeak x hx b hb' hu' with ht | ht
  · exact Or.inl ht
  right
  rw [show b * s x = 4 * r from div_mul_cancel₀ _ hx'.ne'] at ht
  refine ht.trans (lintegral_mono' (Measure.restrict_mono ?_ le_rfl) le_rfl)
  rintro y ⟨hy,hy'⟩
  refine ⟨hy,(intrinsicEDist_triangle S p x y).trans_lt ((add_le_add hd.le hy'.le).trans_lt ?_)⟩
  change E (3 * r) + E (4 * r) < E (16 * r)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)

end RemovableSingularityLean.IntrinsicFlux
