/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeCutOne
import RemovableSingularityLean.OneSidedCurvature.TubeRevBands
import RemovableSingularityLean.OneSidedCurvature.TubeMeasurable
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Positivity

/-!
# The reverse margin inequality for the fourth power of the tilt

§4, w:rev. The positive shift bounds
the number of height bands for each surface. The bound after
summation no longer depends on that number. The small exponent
and the inverse cubic error coefficient precede all margins.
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

theorem tube_rev_uniform {L l Λ : ℝ} (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀)
    {p θ : ℝ} (hp : 0 < p) (hθ : 0 < θ) :
    ∃ B₀ η₀ : ℝ, 0 < B₀ ∧ η₀ ∈ Ioc (0 : ℝ) 1 ∧
    ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
    ∀ {S U V₁ V₂ : Set E3} {e : E3} {w : E3 → ℝ} {τ η ℓ : ℝ},
      let h := graphHeight e w
      let H := fun x => h x + τ
      let f := tubeTilt S e w
      let D := tubeDefect S (leafNormal h) (tubeReference e w)
      let J := fun y => H y ^ (-p) * (f y / H y) ^ (2 + η) + H y ^ (-(p + η)) * D y ^ 2
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      0 < τ → stationary F {y ∈ U | h y = 0} U →
      (∀ y ∈ S, y + (-h y) • e ∈ U) → (∀ y ∈ S, 0 ≤ h y) →
      embedded_surface S → proper_in S U → stationary F S U →
      ℓ ∈ Ioc (0 : ℝ) 1 → η ∈ Ioo (0 : ℝ) η₀ →
      IsOpen V₁ → IsOpen V₂ → IsCompact (closure V₁) → cthickening ℓ V₁ ⊆ V₂ → V₂ ⊆ U →
      cthickening ℓ V₁ ⊆ ball 0 (1 / 4) →
      (∫⁻ y in S ∩ V₁, E (H y ^ (-(p + η) - 2) * f y ^ 4) ∂μ) ≤
        E θ * (∫⁻ y in S ∩ V₂, E (J y) ∂μ) +
        E (B₀ / ℓ ^ 3) * (∫⁻ y in S ∩ U, E (H y ^ (-p)) ∂μ) := by
  obtain ⟨δ,ε,hδ,hε,hbands⟩ := tube_rev_bands hp hθ
  obtain ⟨c,η₀,hc,hη₀,hone⟩ := tube_cut_one hΛ hl hL hJ₀ hδ hε
  have hc' := hc.1
  refine ⟨1 / c ^ 3,η₀,by positivity,hη₀,?_⟩
  intro F hb hh hf hell hjoint
    S U V₁ V₂ e w τ η ℓ h H f D J ho hu he hw hd hm hτ href hfoot hpos hs hpr hstat
    hℓ hη ho₁ ho₂ hk hth hv hball
  have hbound (x) (hx : x ∈ S) : τ ≤ H x := le_add_of_nonneg_left (hpos x hx)
  obtain ⟨hcf,hf',hreg,_⟩ := weight_tilt hs he
    (fun x hx => hw x (hpr.1 hx)) (fun x hx => hd x (hpr.1 hx)) τ
  have hch : ContinuousOn H S := fun x hx => (hreg x hx).continuousAt.continuousWithinAt
  have hD : Measurable (S.domRestrict D) := (tube_defect_measurable hs hpr.1 he hw hd).1
  refine hbands hs ho₁ ho₂ ((self_subset_cthickening _).trans hth) hv hc hℓ hτ
    ⟨hη.1,hη.2.trans_le hη₀.2⟩ hbound hf' hch hcf hD ?_
  intro t ht
  exact hone hb hh hf hell hjoint ho hu he hw hd hm hτ.le href hfoot hpos hs hpr hstat hℓ ht hη
    ho₁ hk hth hv hball


/-- Specialization to one integrand by compactness. -/
theorem tube_rev {F : E3 → E3 → ℝ} {L l Λ : ℝ} (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 ≤ L)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
      l * ‖u‖ ^ 2 ≤ joP F (y,n) u u)
    {p θ : ℝ} (hp : 0 < p) (hθ : 0 < θ) :
    ∃ B₀ η₀ : ℝ, 0 < B₀ ∧ η₀ ∈ Ioc (0 : ℝ) 1 ∧
    ∀ {S U V₁ V₂ : Set E3} {e : E3} {w : E3 → ℝ} {τ η ℓ : ℝ},
      let h := graphHeight e w
      let H := fun x => h x + τ
      let f := tubeTilt S e w
      let D := tubeDefect S (leafNormal h) (tubeReference e w)
      let J := fun y => H y ^ (-p) * (f y / H y) ^ (2 + η) + H y ^ (-(p + η)) * D y ^ 2
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      0 < τ → stationary F {y ∈ U | h y = 0} U →
      (∀ y ∈ S, y + (-h y) • e ∈ U) → (∀ y ∈ S, 0 ≤ h y) →
      embedded_surface S → proper_in S U → stationary F S U →
      ℓ ∈ Ioc (0 : ℝ) 1 → η ∈ Ioo (0 : ℝ) η₀ →
      IsOpen V₁ → IsOpen V₂ → IsCompact (closure V₁) → cthickening ℓ V₁ ⊆ V₂ → V₂ ⊆ U →
      cthickening ℓ V₁ ⊆ ball 0 (1 / 4) →
      (∫⁻ y in S ∩ V₁, E (H y ^ (-(p + η) - 2) * f y ^ 4) ∂μ) ≤
        E θ * (∫⁻ y in S ∩ V₂, E (J y) ∂μ) +
        E (B₀ / ℓ ^ 3) * (∫⁻ y in S ∩ U, E (H y ^ (-p)) ∂μ) := by
  obtain ⟨J₀,hJ₀,hjoint⟩ := tube_chord_bounds_exists hf
  obtain ⟨a,b,ha,hb₀,h⟩ := tube_rev_uniform hΛ hl hL hJ₀ hp hθ
  exact ⟨a,b,ha,hb₀,h hb hh hf hell hjoint⟩

end RemovableSingularityLean.OneSidedCurvature
