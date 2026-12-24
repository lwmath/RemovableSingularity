/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeBallCost
public import RemovableSingularityLean.OneSidedCurvature.TubeBallHigh
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting the large-tilt centers

§4. Fix the tilt threshold before the scale. On each
disjoint intrinsic ball, either a curvature concentration forces
defect energy or the tilt persists on a uniform fraction of the ball.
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

theorem tube_ball_count_uniform {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {F : E3 → E3 → ℝ},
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
      IsOpen U → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      embedded_surface S → proper_in S U → stationary F S U →
      t ∈ Ioc (0 : ℝ) (1 / 8) → 6 * L ^ 2 * t ^ 2 ≤ 1 / 8 → η ∈ Ioo (0 : ℝ) 1 →
      IsCompact (closure V₁) → cthickening t V₁ ⊆ V₂ → V₂ ⊆ U →
      cthickening t V₁ ⊆ ball 0 (1 / 4) →
      ∃ Z : Set E3, Z.Finite ∧ Z ⊆ A ∧
        (∀ x ∈ A, ∃ z ∈ Z, intrinsicEDist S z x < E (2 * t)) ∧
        Nat.card Z * E c ≤ ∫⁻ y in S ∩ V₂, tubeRayEnergy H f D t η y ∂μ := by
  obtain ⟨b,hb',hhigh⟩ := tube_ball_high (L := L) hl hJ₀
  obtain ⟨a,ha,hcost⟩ := tube_ball_cost
  let α := min (1 / 4) (min ((δ / 16) ^ 2 / 10) (δ / 4 / (L + 1)))
  have hδ' := hδ.1
  have ha₀ : 0 < α := by unfold α; positivity
  have ha₁ : α ≤ 1 / 4 := min_le_left _ _
  have ha₂ : 10 * α ≤ (δ / 16) ^ 2 :=
    (le_div_iff₀' (by norm_num : (0 : ℝ) < 10)).mp
      ((min_le_right _ _).trans (min_le_left _ _))
  have ha₃ : L * α ≤ δ / 4 :=
    (mul_le_mul_of_nonneg_right (by linarith : L ≤ L + 1) ha₀.le).trans
      ((le_div_iff₀' (by positivity : 0 < L + 1)).mp
        ((min_le_right _ _).trans (min_le_right _ _)))
  let d := min b (α ^ 2 * (δ / 4) ^ 3)
  have hd' : 0 < d := by unfold d; positivity
  refine ⟨a * d,by positivity,?_⟩
  intro F hb hh hf hell hjoint
    S U V₁ V₂ e w τ η t h H f D A ho he hw hd hm hs hp hstat ht hsmall hη hk hth hv hball
  let K := cthickening t (closure V₁)
  have hkv : K ⊆ V₂ := by unfold K; rwa [cthickening_closure]
  have ht' := ht.1
  have hkc : IsCompact (S ∩ K) := hp.isCompact_inter hk.cthickening (hkv.trans hv)
  have haS : A ⊆ S := fun _ hx => hx.1.1
  have hak : A ⊆ S ∩ K :=
    fun _ hx => ⟨hx.1.1,self_subset_cthickening _ (subset_closure hx.1.2)⟩
  refine tube_ball_packing hs ht' haS ⟨_,hkc,inter_subset_left,hak⟩ ?_ ?_
  · intro x hx y _ hy
    refine hth (mem_cthickening_of_edist_le y x t V₁ hx.1.2 ?_)
    rw [edist_comm]
    exact (edist_le_intrinsicEDist _ _ _).trans hy.le
  intro x hx
  have hxt : closedBall x t ⊆ cthickening t V₁ := fun y hy =>
    mem_cthickening_of_dist_le y x t V₁ hx.1.2 (mem_closedBall.mp hy)
  have hxu := hxt.trans (hth.trans hv)
  refine hcost he hw hd hm hs hp ht' hd' hxu hx.2.1 ?_
  rcases lt_or_ge (cappedRadius S t x) (t / 2) with hr | hr
  · obtain ⟨p,hp',r,hr',hh'⟩ :=
      hhigh hb hh hf hell hjoint ho he hw hd hm hs hp hstat hx.1.1 hxu (hxt.trans hball) ht hsmall hr
    refine ⟨p,hp',r,hr',?_⟩
    intro y hy hy'
    obtain ⟨hy₁,hy₂,hy₃⟩ := hh' y hy hy'
    have hfy : 0 ≤ f y := by unfold f tubeTilt; positivity
    refine ⟨hy₁,hy₂,(min_le_left _ _).trans (hy₃.trans ?_)⟩
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (div_nonneg (Real.rpow_nonneg hfy _) (sq_nonneg _))) (sq_nonneg _)
  · have ht₁ : t ≤ 1 := by linarith only [ht.2]
    refine ⟨x,hx.1.1,α * t,⟨by positivity,(mul_le_of_le_one_right ha₀.le ht₁).trans
      (by linarith only [ha₁])⟩,?_⟩
    intro y hy hy'
    obtain ⟨hy₁,hy₂,hy₃⟩ := tube_ball_tilt he hw hd hm hs hx.1.1 hxu hL hδ' ⟨ht',ht₁⟩
      ⟨ha₀,ha₁⟩ ha₂ ha₃ hx.2.2 hr y hy hy'
    refine ⟨hy₁,hy₂,(min_le_right _ _).trans ((tube_ball_power hδ hη ht' hy₃).trans ?_)⟩
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)


/-- Specialization to one integrand by compactness. -/
theorem tube_ball_count {F : E3 → E3 → ℝ} {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
      l * ‖u‖ ^ 2 ≤ joP F (y,n) u u)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S U V₁ V₂ : Set E3} {e : E3} {w : E3 → ℝ} {τ η t : ℝ},
      let h := graphHeight e w
      let H := fun x => h x + τ
      let f := tubeTilt S e w
      let D := tubeDefect S (leafNormal h) (tubeReference e w)
      let A := {x ∈ S ∩ V₁ | H x < 2 * t ∧ δ ≤ f x}
      IsOpen U → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      embedded_surface S → proper_in S U → stationary F S U →
      t ∈ Ioc (0 : ℝ) (1 / 8) → 6 * L ^ 2 * t ^ 2 ≤ 1 / 8 → η ∈ Ioo (0 : ℝ) 1 →
      IsCompact (closure V₁) → cthickening t V₁ ⊆ V₂ → V₂ ⊆ U →
      cthickening t V₁ ⊆ ball 0 (1 / 4) →
      ∃ Z : Set E3, Z.Finite ∧ Z ⊆ A ∧
        (∀ x ∈ A, ∃ z ∈ Z, intrinsicEDist S z x < E (2 * t)) ∧
        Nat.card Z * E c ≤ ∫⁻ y in S ∩ V₂, tubeRayEnergy H f D t η y ∂μ := by
  obtain ⟨J₀,hJ₀,hjoint⟩ := tube_chord_bounds_exists hf
  obtain ⟨a,ha,h⟩ := tube_ball_count_uniform hl hL hJ₀ hδ
  exact ⟨a,ha,h hb hh hf hell hjoint⟩

end RemovableSingularityLean.OneSidedCurvature
