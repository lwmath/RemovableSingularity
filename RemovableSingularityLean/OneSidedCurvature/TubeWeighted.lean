/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.WeightTube
public import RemovableSingularityLean.OneSidedCurvature.TubeDir
public import RemovableSingularityLean.OneSidedCurvature.TubeRev
import RemovableSingularityLean.OneSidedCurvature.WeightVariation
import RemovableSingularityLean.OneSidedCurvature.WeightIteration
import Mathlib.Tactic.Positivity

/-!
# Weighted curvature and radius tail in the positive tube

§4, w:wp. Fix the tilt coefficient,
choose the absorption threshold and take the exponent below both
the reverse and higher-integrability thresholds. Only then choose
the cap and the width. The constants precede the window. Both
bounds share the same exponent and shifted height.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ

open InnerProductSpace Metric RemovalCriteria
local notation "B" => ball (0 : E3) 1

local notation "O" => ball (0 : E3) (1 / 4)

theorem tube_weighted_width_uniform {L l Λ : ℝ} (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀)
    {p : ℝ} (hp : 0 < p) :
    ∃ η₀ : ℝ, η₀ ∈ Ioc (0 : ℝ) 1 ∧ ∀ η ∈ Ioo 0 η₀, ∀ {d r : ℝ},
      0 < d → 0 < r → ∃ C A a : ℝ, 0 < C ∧ 0 < A ∧ 0 < a ∧
      ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
      ∀ {K U : Set E3}, IsCompact K → IsOpen U → cthickening r K ⊆ U ∩ O →
      U ⊆ closedBall 0 (1 / 2) →
        ∀ {S : Set E3} {e : E3} {w : E3 → ℝ} {τ : ℝ},
          let μ := surfaceMeasure E3
          let h := graphHeight e w
          let H := fun x => h x + τ
          let f := tubeTilt S e w
          let D := tubeDefect S (leafNormal h) (tubeReference e w)
          let s := 2 + η
          let V := U ∩ {x | 0 < h x}
          let M := ∫⁻ x in S ∩ U, E (H x ^ (-p)) ∂μ
          0 < τ → (∀ x ∈ S, H x ≤ 1) → ‖e‖ = 1 →
          (∀ x ∈ U, ContDiffAt ℝ 2 w (x - ⟪e,x⟫ • e)) →
          (∀ x ∈ U, ‖fderiv ℝ w (x - ⟪e,x⟫ • e)‖ ≤ 1) →
          (∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ w) (x - ⟪e,x⟫ • e)‖ ≤ L) →
          stationary F {y ∈ U | h y = 0} U → (∀ y ∈ S, y + (-h y) • e ∈ U) →
          embedded_surface S → proper_in S V → (∀ x ∈ closure S ∩ U, h x ≠ 0) →
          stationary F S V → stable F S V →
          (∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
            ∃ N : E3 → E3, ContinuousOn N (S ∩ W) ∧
              ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
          (∫⁻ x in S ∩ K, E (H x ^ (-p) *
            ((f x / H x) ^ s + gapBaseCurvature S x ^ s + H x ^ (-η) * D x ^ 2)) ∂μ) ≤
              E C * M ∧
          ∀ t ∈ Ioc 0 a,
            (∫⁻ x in {x ∈ S ∩ K | cappedRadius S d x < t}, E (H x ^ (-p)) ∂μ) ≤
              E (A * t ^ s) * M := by
  obtain ⟨c,hc,hdirect⟩ := tube_dir_uniform hΛ hl hL hJ₀ hp
  obtain ⟨θ,hθ,hsmall⟩ := weight_choose_theta hc.le zero_lt_one
  obtain ⟨a₀,ha₀,hdir⟩ := hdirect hθ.1
  obtain ⟨b,η₁,hb₀,hη₁,hrev⟩ := tube_rev_uniform hΛ hl hL hJ₀ hp hθ.1
  obtain ⟨η₂,hη₂,hη₂',hwp⟩ := weight_tube_of_margins hl hJ₀
  refine ⟨min η₁ η₂,⟨lt_min hη₁.1 hη₂,(min_le_right _ _).trans hη₂'⟩,?_⟩
  intro η hη d r hd hr
  have he₁ : η ∈ Ioo (0 : ℝ) η₁ := ⟨hη.1,(lt_min_iff.mp hη.2).1⟩
  have he₂ : η ∈ Ioo (0 : ℝ) η₂ := ⟨hη.1,(lt_min_iff.mp hη.2).2⟩
  obtain ⟨C,A,a,hC,hA,ha,hest⟩ :=
    hwp η he₂ hp hd hc.le ha₀ hb₀.le hsmall hr
  refine ⟨C,A,a,hC,hA,ha,?_⟩
  intro F hb hh hf hell hjoint
    K U hk ho hku hu S e w τ μ h H f D s V M hτ hH he hw hsl hm href hfoot hs hpr hmiss hstat hstable hor
  have hb' (x) (hx : x ∈ B) n hn := (hb x hx n hn).1
  have hch : ContinuousOn h U := fun x hx =>
    (graphHeight_jet_bounds he (hw x hx) (hsl x hx) (hm x hx)).1.continuousAt.continuousWithinAt
  obtain ⟨hpr',hstat',_⟩ := weight_lower_face ho hch hpr hmiss hstat hstable
  have hpos (x) (hx : x ∈ S) : 0 ≤ h x := (show 0 < h x from (hpr.1 hx).2).le
  refine hest hb' hh hf hell hjoint hk ho hku hu hτ he hw hsl hs hpr hmiss hstat hstable hor ?_
  intro V₁ V₂ r ho₁ ho₂ hk₁ hk₂ hv hr hth
  have hvu := hv.trans inter_subset_left
  have hvo := (subset_closure.trans hv).trans inter_subset_right
  exact ⟨hdir hb hh hf hell hjoint ⟨hη.1,he₂.2.trans_le hη₂'⟩ hτ hH ho hu he hw hsl hm href hs hpr hmiss
      hstat hstable hor hfoot ho₁ ho₂ hk₁ hk₂ hvu hr hth,
    hrev hb hh hf hell hjoint ho hu he hw hsl hm hτ href hfoot hpos hs hpr' hstat' hr he₁ ho₁ ho₂ hk₁
      hth (subset_closure.trans hvu) (hth.trans hvo)⟩

/-- Specialization to one integrand by compactness. -/
theorem tube_weighted_width {F : E3 → E3 → ℝ} {L l Λ : ℝ} (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 ≤ L)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
      l * ‖u‖ ^ 2 ≤ joP F (y,n) u u)
    {p : ℝ} (hp : 0 < p) :
    ∃ η₀ : ℝ, η₀ ∈ Ioc (0 : ℝ) 1 ∧ ∀ η ∈ Ioo 0 η₀, ∀ {d r : ℝ},
      0 < d → 0 < r → ∃ C A a : ℝ, 0 < C ∧ 0 < A ∧ 0 < a ∧
      ∀ {K U : Set E3}, IsCompact K → IsOpen U → cthickening r K ⊆ U ∩ O →
      U ⊆ closedBall 0 (1 / 2) →
        ∀ {S : Set E3} {e : E3} {w : E3 → ℝ} {τ : ℝ},
          let μ := surfaceMeasure E3
          let h := graphHeight e w
          let H := fun x => h x + τ
          let f := tubeTilt S e w
          let D := tubeDefect S (leafNormal h) (tubeReference e w)
          let s := 2 + η
          let V := U ∩ {x | 0 < h x}
          let M := ∫⁻ x in S ∩ U, E (H x ^ (-p)) ∂μ
          0 < τ → (∀ x ∈ S, H x ≤ 1) → ‖e‖ = 1 →
          (∀ x ∈ U, ContDiffAt ℝ 2 w (x - ⟪e,x⟫ • e)) →
          (∀ x ∈ U, ‖fderiv ℝ w (x - ⟪e,x⟫ • e)‖ ≤ 1) →
          (∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ w) (x - ⟪e,x⟫ • e)‖ ≤ L) →
          stationary F {y ∈ U | h y = 0} U → (∀ y ∈ S, y + (-h y) • e ∈ U) →
          embedded_surface S → proper_in S V → (∀ x ∈ closure S ∩ U, h x ≠ 0) →
          stationary F S V → stable F S V →
          (∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
            ∃ N : E3 → E3, ContinuousOn N (S ∩ W) ∧
              ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
          (∫⁻ x in S ∩ K, E (H x ^ (-p) *
            ((f x / H x) ^ s + gapBaseCurvature S x ^ s + H x ^ (-η) * D x ^ 2)) ∂μ) ≤
              E C * M ∧
          ∀ t ∈ Ioc 0 a,
            (∫⁻ x in {x ∈ S ∩ K | cappedRadius S d x < t}, E (H x ^ (-p)) ∂μ) ≤
              E (A * t ^ s) * M := by
  obtain ⟨J₀,hJ₀,hjoint⟩ := tube_chord_bounds_exists hf
  obtain ⟨η₀,hη₀,h⟩ := tube_weighted_width_uniform hΛ hl hL hJ₀ hp
  refine ⟨η₀,hη₀,?_⟩
  intro η hη d r hd hr
  obtain ⟨C,A,a,hC,hA,ha,hest⟩ := h η hη hd hr
  exact ⟨C,A,a,hC,hA,ha,hest hb hh hf hell hjoint⟩


theorem tube_weighted {F : E3 → E3 → ℝ} {L l Λ : ℝ} (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 ≤ L)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
      l * ‖u‖ ^ 2 ≤ joP F (y,n) u u)
    {p : ℝ} (hp : 0 < p) :
    ∃ η₀ : ℝ, η₀ ∈ Ioc (0 : ℝ) 1 ∧ ∀ η ∈ Ioo 0 η₀, ∀ {d : ℝ} {K U : Set E3},
      0 < d → IsCompact K → IsOpen U → K ⊆ U ∩ O → U ⊆ closedBall 0 (1 / 2) →
      ∃ C A a : ℝ, 0 < C ∧ 0 < A ∧ 0 < a ∧
        ∀ {S : Set E3} {e : E3} {w : E3 → ℝ} {τ : ℝ},
          let μ := surfaceMeasure E3
          let h := graphHeight e w
          let H := fun x => h x + τ
          let f := tubeTilt S e w
          let D := tubeDefect S (leafNormal h) (tubeReference e w)
          let s := 2 + η
          let V := U ∩ {x | 0 < h x}
          let M := ∫⁻ x in S ∩ U, E (H x ^ (-p)) ∂μ
          0 < τ → (∀ x ∈ S, H x ≤ 1) → ‖e‖ = 1 →
          (∀ x ∈ U, ContDiffAt ℝ 2 w (x - ⟪e,x⟫ • e)) →
          (∀ x ∈ U, ‖fderiv ℝ w (x - ⟪e,x⟫ • e)‖ ≤ 1) →
          (∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ w) (x - ⟪e,x⟫ • e)‖ ≤ L) →
          stationary F {y ∈ U | h y = 0} U → (∀ y ∈ S, y + (-h y) • e ∈ U) →
          embedded_surface S → proper_in S V → (∀ x ∈ closure S ∩ U, h x ≠ 0) →
          stationary F S V → stable F S V →
          (∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
            ∃ N : E3 → E3, ContinuousOn N (S ∩ W) ∧
              ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
          (∫⁻ x in S ∩ K, E (H x ^ (-p) *
            ((f x / H x) ^ s + gapBaseCurvature S x ^ s + H x ^ (-η) * D x ^ 2)) ∂μ) ≤
              E C * M ∧
          ∀ t ∈ Ioc 0 a,
            (∫⁻ x in {x ∈ S ∩ K | cappedRadius S d x < t}, E (H x ^ (-p)) ∂μ) ≤
              E (A * t ^ s) * M := by
  obtain ⟨η₀,hη₀,h⟩ := tube_weighted_width hΛ hl hL hb hh hf hell hp
  refine ⟨η₀,hη₀,?_⟩
  intro η hη d K U hd hk ho hku hu
  obtain ⟨r,hr,hth⟩ := hk.exists_cthickening_subset_open (ho.inter isOpen_ball) hku
  obtain ⟨C,A,a,hC,hA,ha,hest⟩ := h η hη hd hr
  exact ⟨C,A,a,hC,hA,ha,hest hk ho hth hu⟩

end RemovableSingularityLean.OneSidedCurvature
