/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeQBound
public import RemovableSingularityLean.OneSidedCurvature.WeightTilt
import RemovableSingularityLean.OneSidedCurvature.WeightVariation
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology

/-!
# The Q estimate on the positive side of a stationary graph

§4. Work with the actual geometric defect. The coefficient
of K₄ is fixed before θ, the integrand, the margin, the shift and the surface.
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
open scoped ENNReal
local notation "E" => ENNReal.ofReal

theorem tube_q_uniform {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) {p : ℝ} (hp : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ {θ : ℝ}, 0 < θ → ∃ A : ℝ, 0 < A ∧
    ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
    ∀ {η τ : ℝ} {S U : Set E3} {e : E3} {w : E3 → ℝ},
      let h := graphHeight e w
      let H := fun x => h x + τ
      let f := tubeTilt S e w
      let d := tubeDefect S (leafNormal h) (tubeReference e w)
      let I := fun x => H x ^ (-p) * (f x / H x) ^ (2 + η)
      let T := fun x => H x ^ (-(p + η) - 2) * f x ^ 4
      let V := U ∩ {x | 0 < h x}
      η ∈ Ioo (0 : ℝ) 1 → 0 < τ → (∀ x ∈ S, H x ≤ 1) →
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e)) →
      (∀ z ∈ U, ‖D w (z - ⟪e,z⟫ • e)‖ ≤ 1) →
      (∀ z ∈ U, ‖D (D w) (z - ⟪e,z⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → proper_in S V →
      (∀ x ∈ closure S ∩ U, h x ≠ 0) → stationary F S V → stable F S V →
      (∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
        ∃ N : E3 → E3, ContinuousOn N (S ∩ W) ∧
          ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
      (∀ y ∈ S, y + (-h y) • e ∈ U) →
      ∀ {V₁ V₂ : Set E3} {r : ℝ}, IsOpen V₁ → IsOpen V₂ →
      IsCompact (closure V₁) → V₂ ⊆ U → r ∈ Ioc (0 : ℝ) 1 → cthickening r V₁ ⊆ V₂ →
      (∫⁻ y in S ∩ V₁, E (H y ^ (-(p + η)) * d y ^ 2) ∂μ) ≤
        E c * (∫⁻ y in S ∩ V₂, E (T y) ∂μ) +
        E θ * (∫⁻ y in S ∩ V₂, E (I y) ∂μ) +
        E (A / r ^ 3) * (∫⁻ y in S ∩ U, E (H y ^ (-p)) ∂μ) := by
  obtain ⟨C,hC,hD⟩ := tube_d_uniform hl hL hJ₀
  obtain ⟨c,hc,hbound⟩ := tube_q_bound hp hC
  refine ⟨c,hc,?_⟩
  intro θ hθ
  obtain ⟨A,hA,hq⟩ := hbound hθ
  refine ⟨A,hA,?_⟩
  intro F hb hh hf hell hjet
    η τ S U e w h H f d I T V hη hτ hH ho hu he hw hd hm href hs hpr hmiss hstat hstable
    hor hfoot V₁ V₂ r ho₁ ho₂ hk hv hr hth
  have hch : ContinuousOn h U := fun x hx =>
    (graphHeight_jet_bounds he (hw x hx) (hd x hx) le_rfl).1.continuousAt.continuousWithinAt
  obtain ⟨hp',hstat',hstable'⟩ := weight_lower_face ho hch hpr hmiss hstat hstable
  obtain ⟨hcf,hf',hreg,hgrad⟩ := weight_tilt hs he
    (fun x hx => hw x (hp'.1 hx)) (fun x hx => hd x (hp'.1 hx)) τ
  refine hq (h := h) (H := H) (f := f) (d := d) hη hr hs hp' ho₁ ho₂ hk hth hv
    (fun x hx => ⟨add_pos (hpr.1 hx).2 hτ,hH x hx⟩)
    (fun x hx => ⟨le_of_lt (hpr.1 hx).2,le_add_of_nonneg_right hτ.le⟩)
    hreg hcf hf' hgrad ?_
  exact fun u hku hlu => hD hb hh hf hell hjet ho hu he hw hd hm href hs hp'.1 hstat' hstable' hor hfoot hku hlu

/-- Specialization to one integrand by compactness. -/
theorem tube_q {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
      l * ‖u‖ ^ 2 ≤ joP F (y,n) u u)  {p : ℝ} (hp : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ {θ : ℝ}, 0 < θ → ∃ A : ℝ, 0 < A ∧
    ∀ {η τ : ℝ} {S U : Set E3} {e : E3} {w : E3 → ℝ},
      let h := graphHeight e w
      let H := fun x => h x + τ
      let f := tubeTilt S e w
      let d := tubeDefect S (leafNormal h) (tubeReference e w)
      let I := fun x => H x ^ (-p) * (f x / H x) ^ (2 + η)
      let T := fun x => H x ^ (-(p + η) - 2) * f x ^ 4
      let V := U ∩ {x | 0 < h x}
      η ∈ Ioo (0 : ℝ) 1 → 0 < τ → (∀ x ∈ S, H x ≤ 1) →
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e)) →
      (∀ z ∈ U, ‖D w (z - ⟪e,z⟫ • e)‖ ≤ 1) →
      (∀ z ∈ U, ‖D (D w) (z - ⟪e,z⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → proper_in S V →
      (∀ x ∈ closure S ∩ U, h x ≠ 0) → stationary F S V → stable F S V →
      (∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
        ∃ N : E3 → E3, ContinuousOn N (S ∩ W) ∧
          ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
      (∀ y ∈ S, y + (-h y) • e ∈ U) →
      ∀ {V₁ V₂ : Set E3} {r : ℝ}, IsOpen V₁ → IsOpen V₂ →
      IsCompact (closure V₁) → V₂ ⊆ U → r ∈ Ioc (0 : ℝ) 1 → cthickening r V₁ ⊆ V₂ →
      (∫⁻ y in S ∩ V₁, E (H y ^ (-(p + η)) * d y ^ 2) ∂μ) ≤
        E c * (∫⁻ y in S ∩ V₂, E (T y) ∂μ) +
        E θ * (∫⁻ y in S ∩ V₂, E (I y) ∂μ) +
        E (A / r ^ 3) * (∫⁻ y in S ∩ U, E (H y ^ (-p)) ∂μ) := by
  obtain ⟨J₀,hJ₀,hjet⟩ := tube_chord_bounds_exists hf
  obtain ⟨C,hC,h⟩ := tube_q_uniform hl hL hJ₀ hp
  refine ⟨C,hC,?_⟩
  intro θ hθ
  obtain ⟨A,hA,hbound⟩ := h hθ
  exact ⟨A,hA,hbound hb hh hf hell hjet⟩

end RemovableSingularityLean.OneSidedCurvature
