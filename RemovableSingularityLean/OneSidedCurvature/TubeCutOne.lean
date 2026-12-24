/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeCutSmall
import RemovableSingularityLean.OneSidedCurvature.TubeCutLow
import RemovableSingularityLean.OneSidedCurvature.TubeLow
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Positivity

/-!
# Small large-tilt integral at one height scale

§4. Insert the intrinsic cutoff into the low-height
estimate at height 2t. The arbitrarily small coefficient is fixed
before the shift, the scale and the surfaces.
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

theorem tube_cut_one {L l Λ : ℝ} (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ c η₀ : ℝ, c ∈ Ioc (0 : ℝ) 1 ∧ η₀ ∈ Ioc (0 : ℝ) 1 ∧
    ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
    ∀ {S U V₁ V₂ : Set E3} {e : E3} {w : E3 → ℝ} {τ η t ℓ : ℝ},
      let h := graphHeight e w
      let H := fun x => h x + τ
      let f := tubeTilt S e w
      let D := tubeDefect S (leafNormal h) (tubeReference e w)
      let A := {x ∈ S ∩ V₁ | H x < 2 * t ∧ δ ≤ f x}
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      0 ≤ τ → stationary F {y ∈ U | h y = 0} U →
      (∀ y ∈ S, y + (-h y) • e ∈ U) → (∀ y ∈ S, 0 ≤ h y) →
      embedded_surface S → proper_in S U → stationary F S U →
      ℓ ∈ Ioc (0 : ℝ) 1 → t ∈ Ioc (0 : ℝ) (c * ℓ) → η ∈ Ioo (0 : ℝ) η₀ →
      IsOpen V₁ → IsCompact (closure V₁) → cthickening ℓ V₁ ⊆ V₂ → V₂ ⊆ U →
      cthickening ℓ V₁ ⊆ ball 0 (1 / 4) →
      (∫⁻ y in A, E (f y ^ 2 / t ^ 2) ∂μ) ≤
        E ε * ∫⁻ y in S ∩ V₂, tubeRayEnergy H f D t η y ∂μ := by
  obtain ⟨K,hK,hlow⟩ := tube_low_uniform hl hΛ hL hJ₀
  obtain ⟨c,η₀,hc,hη₀,hcut⟩ := tube_cut_small hl hL hJ₀ hδ
    (by positivity : 0 < ε / (4 * K))
  refine ⟨c,η₀,hc,hη₀,?_⟩
  intro F hb hh hf hell hjoint
    S U V₁ V₂ e w τ η t ℓ h H f D A ho hu he hw hd hm hτ href hfoot hpos hs hp hstat
    hℓ ht hη hv₁ hk hth hv hball
  have hb' (x) (hx : x ∈ B) n hn := (hb x hx n hn).1
  obtain ⟨ζ,hlip,hcomp,heq,hcost⟩ := hcut hb' hh hf hell hjoint (τ := τ) ho hu he hw hd hm hs hp hstat
    hℓ ht hη hk hth hv hball
  obtain ⟨hcf,_,hreg,_⟩ := weight_tilt hs he
    (fun x hx => hw x (hp.1 hx)) (fun x hx => hd x (hp.1 hx)) τ
  let T := {y ∈ S | H y < 2 * t}
  have hmS := measurableSet_gap_surface hs
  have hmt : MeasurableSet T := by
    have hcont : ContinuousOn H S := fun y hy => (hreg y hy).continuousAt.continuousWithinAt
    have hme : Measurable (fun y : S => H y) :=
      (continuousOn_iff_continuous_domRestrict.mp hcont).measurable
    have he' : T = ((↑) : S → E3) '' {y : S | H y < 2 * t} := by
      ext y
      exact ⟨fun h => ⟨⟨y,h.1⟩,h.2,rfl⟩,by rintro ⟨z,hz,rfl⟩; exact ⟨z.property,hz⟩⟩
    rw [he']
    exact hmS.subtype_image (measurableSet_lt hme measurable_const)
  have hma : MeasurableSet A := by
    have hme : Measurable (fun y : S => f y) :=
      (continuousOn_iff_continuous_domRestrict.mp hcf).measurable
    have he' : A = (T ∩ V₁) ∩ ((↑) : S → E3) '' {y : S | δ ≤ f y} := by
      ext y
      constructor
      · exact fun h => ⟨⟨⟨h.1.1,h.2.1⟩,h.1.2⟩,⟨y,h.1.1⟩,h.2.2,rfl⟩
      rintro ⟨⟨⟨hy,hl'⟩,hv'⟩,z,hz,rfl⟩
      exact ⟨⟨hy,hv'⟩,hl',hz⟩
    rw [he']
    exact (hmt.inter hv₁.measurableSet).inter
      (hmS.subtype_image (measurableSet_le measurable_const hme))
  have htest := (hlow hb hh hf hell hjoint ho hu he hw hd hm href hs hp hstat hfoot hlip hcomp).1
    hpos τ hτ (2 * t) (mul_pos zero_lt_two ht.1)
  have hbound := tube_cut_low hs ho hp hmt (fun _ hx => hx.1) hma
    (fun _ hx => ⟨hx.1.1,hx.2.1⟩) hcf hlip hcomp heq hK ht.1 htest
  refine hbound.trans ((mul_le_mul_right hcost _).trans_eq ?_)
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * K),
    mul_div_cancel₀ _ (by positivity : 4 * K ≠ 0)]


end RemovableSingularityLean.OneSidedCurvature
