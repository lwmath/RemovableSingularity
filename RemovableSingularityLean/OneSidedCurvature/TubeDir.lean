/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeI
public import RemovableSingularityLean.OneSidedCurvature.TubeQ
import RemovableSingularityLean.OneSidedCurvature.TubeDirCombine
import RemovableSingularityLean.OneSidedCurvature.WeightVariation
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Linarith

/-!
# The direct weighted margin inequality

§4. Use a middle open region with
one third of the original closed margin available on each side.
Choose the coefficient of K₄ before θ and the exponent increment.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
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


theorem tube_dir_uniform {L l Λ : ℝ} (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 ≤ L)
    {J₁ : ℝ} (hJ₁ : 0 < J₁) {p : ℝ} (hp : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ {θ : ℝ}, 0 < θ → ∃ A : ℝ, 0 < A ∧
    ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₁ →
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
      IsCompact (closure V₁) → IsCompact (closure V₂) → closure V₂ ⊆ U →
      r ∈ Ioc (0 : ℝ) 1 → cthickening r V₁ ⊆ V₂ →
      (∫⁻ y in S ∩ V₁, E (I y + H y ^ (-(p + η)) * d y ^ 2) ∂μ) ≤
        E c * (∫⁻ y in S ∩ V₂, E (T y) ∂μ) +
        E θ * (∫⁻ y in S ∩ V₂, E (I y) ∂μ) +
        E (A / r ^ 3) * (∫⁻ y in S ∩ U, E (H y ^ (-p)) ∂μ) := by
  obtain ⟨c,hc,hi⟩ := tube_i hΛ hl hL hJ₁ hp
  obtain ⟨k,hk,hq⟩ := tube_q_uniform hl hL hJ₁ hp
  obtain ⟨C,hC,hcomb⟩ := tube_dir_combine hc hk
  refine ⟨C,hC,?_⟩
  intro θ hθ
  obtain ⟨α,β,hα,hβ,hc'⟩ := hcomb hθ
  obtain ⟨A,hA,hI⟩ := hi hα
  obtain ⟨B₀,hB,hQ⟩ := hq hβ
  obtain ⟨D₀,hD,hbound⟩ := hc' hA hB
  refine ⟨D₀,hD,?_⟩
  intro F hb hh hf hell hjoint
    η τ S U e w h H f d I T V hη hτ hH ho hu he hw hd hm href hs hpr hmiss hstat hstable
    hor hfoot V₁ V₂ r ho₁ ho₂ hk₁ hk₂ hv hr hth
  have hb' (x) (hx : x ∈ B) n hn := (hb x hx n hn).1
  let W := thickening (r / 2) V₁
  have hW : IsOpen W := isOpen_thickening
  have h₁ : cthickening (r / 3) V₁ ⊆ W :=
    cthickening_subset_thickening' (half_pos hr.1) (by linarith only [hr.1]) _
  have hr' : r / 3 ∈ Ioc (0 : ℝ) 1 :=
    ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
  have h₂ : cthickening (r / 3) W ⊆ V₂ :=
    (cthickening_thickening_subset hr'.1.le (r / 2) V₁).trans
      ((cthickening_mono (by linarith only [hr.1]) V₁).trans hth)
  have hcl : closure W ⊆ V₂ := (closure_subset_cthickening _ _).trans h₂
  have hsub := hcl.trans subset_closure
  have hkW := hk₂.of_isClosed_subset isClosed_closure hsub
  have hch : ContinuousOn h U := fun x hx =>
    (graphHeight_jet_bounds he (hw x hx) (hd x hx) le_rfl).1.continuousAt.continuousWithinAt
  obtain ⟨hp',hstat',_⟩ := weight_lower_face ho hch hpr hmiss hstat hstable
  have hpos (x) (hx : x ∈ S) : 0 ≤ h x ∧ H x ≤ 1 := ⟨(hpr.1 hx).2.le,hH x hx⟩
  have hI' := hI hb hh hf hell hjoint hη hτ hpos ho hu he hw hd hm href hs hp' hstat' hor hfoot
    ho₁ hW hk₁ hkW (hsub.trans hv) hr' h₁
  have hQ' := hQ hb' hh hf hell hjoint hη hτ hH ho hu he hw hd hm href hs hpr hmiss hstat hstable hor hfoot
    hW ho₂ hkW (subset_closure.trans hv) hr' h₂
  let Q := fun y => H y ^ (-(p + η)) * d y ^ 2
  have hadd : (∫⁻ y in S ∩ V₁, E (I y + Q y) ∂μ) ≤
      (∫⁻ y in S ∩ V₁, E (I y) ∂μ) + (∫⁻ y in S ∩ V₁, E (Q y) ∂μ) := by
    obtain ⟨hcf,_,hreg,_⟩ := weight_tilt hs he
      (fun x hx => hw x (hp'.1 hx)) (fun x hx => hd x (hp'.1 hx)) τ
    have hcont : ContinuousOn H S := fun x hx => (hreg x hx).continuousAt.continuousWithinAt
    have hi' : ContinuousOn I S := (tube_i_cont hη.1 p
      (fun _ hx => add_pos (hpr.1 hx).2 hτ) hcont hcf).1
    have hms := (measurableSet_gap_surface hs).inter ho₁.measurableSet
    rw [← lintegral_add_left' ((hi'.mono inter_subset_left).aemeasurable hms).ennreal_ofReal]
    exact lintegral_mono fun _ => ENNReal.ofReal_add_le
  have hmono : S ∩ W ⊆ S ∩ V₂ := inter_subset_inter_right S (subset_closure.trans hcl)
  refine hadd.trans (hbound hr.1 ?_ hQ'
    (lintegral_mono_set (inter_subset_inter_right S ((self_subset_cthickening V₁).trans h₁))))
  exact hI'.trans (add_le_add (add_le_add
    (mul_le_mul_right (add_le_add le_rfl (lintegral_mono_set hmono)) _)
    (mul_le_mul_right (lintegral_mono_set hmono) _)) le_rfl)


/-- Specialization to one integrand by compactness. -/
theorem tube_dir {L l Λ : ℝ} (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 ≤ L)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
      l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) {p : ℝ} (hp : 0 < p) :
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
      IsCompact (closure V₁) → IsCompact (closure V₂) → closure V₂ ⊆ U →
      r ∈ Ioc (0 : ℝ) 1 → cthickening r V₁ ⊆ V₂ →
      (∫⁻ y in S ∩ V₁, E (I y + H y ^ (-(p + η)) * d y ^ 2) ∂μ) ≤
        E c * (∫⁻ y in S ∩ V₂, E (T y) ∂μ) +
        E θ * (∫⁻ y in S ∩ V₂, E (I y) ∂μ) +
        E (A / r ^ 3) * (∫⁻ y in S ∩ U, E (H y ^ (-p)) ∂μ) := by
  obtain ⟨J₁,hJ₁,hjoint⟩ := tube_chord_bounds_exists hf
  obtain ⟨C,hC,h⟩ := tube_dir_uniform hΛ hl hL hJ₁ hp
  refine ⟨C,hC,?_⟩
  intro θ hθ
  obtain ⟨A,hA,hbound⟩ := h hθ
  exact ⟨A,hA,hbound hb hh hf hell hjoint⟩

end RemovableSingularityLean.OneSidedCurvature
