/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeRaySum
public import RemovableSingularityLean.OneSidedCurvature.TubeRayDefect
public import RemovableSingularityLean.OneSidedCurvature.TubeRayGauss
import RemovableSingularityLean.OneSidedCurvature.TubeMeasurable
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Intrinsic tube area at low height

§4. For arbitrary finite centers on the stationary
surface, bound the area of their intrinsic tube at height below 2t.
The remaining counting term is explicit. No large-tilt packing
bound or assumption on the areas of intrinsic balls enters.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3


open Metric RemovalCriteria
local notation "B" => ball (0 : E3) 1

theorem tube_ray_mass {L l : ℝ} (hl : 0 < l) {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
    ∀ {S U V₁ V₂ Z : Set E3} {e : E3} {w : E3 → ℝ} {τ η t R : ℝ},
      let h := graphHeight e w
      let H := fun x => h x + τ
      let f := tubeTilt S e w
      let D := tubeDefect S (leafNormal h) (tubeReference e w)
      let V := {y ∈ S | ∃ b ∈ Z, intrinsicEDist S b y < E (R * t)}
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      embedded_surface S → proper_in S U → stationary F S U →
      0 < t → 2 ≤ R → η ∈ Ioo (0 : ℝ) 1 → η * Real.log R ≤ 1 → A₀ * (R * t) ^ 2 ≤ 1 / 8 →
      IsCompact (closure V₁) → cthickening (R * t) V₁ ⊆ V₂ → V₂ ⊆ U →
      Z.Finite → Z ⊆ S ∩ V₁ →
      (∫⁻ y in V, if H y < 2 * t then (1 : ℝ≥0∞) else 0 ∂μ) ≤
        E ((R * t) ^ 2) * (Nat.card Z * (E svAreaFactor * E (8 * Real.pi)) +
          E ((4 + 1024 * Real.exp 1) * (1 + Real.log R)) *
            ∫⁻ y in S ∩ V₂, tubeRayEnergy H f D t η y ∂μ) := by
  obtain ⟨A,hA,hgauss⟩ := tube_ray_gauss hl hJ₀
  let A₀ := A + 6 * L ^ 2 + 1
  have hC : 0 < A₀ := by unfold A₀; positivity
  refine ⟨A₀,hC,?_⟩
  intro F hb hh hf hell hjet S U V₁ V₂ Z e w τ η t R h H f D V ho hu he hw hd hm hs hp hstat
    ht hR hη hsmall hshort hk hth hv hz hsub
  let K := cthickening (R * t) (closure V₁)
  have hc : IsCompact K := hk.cthickening
  have hkv : K ⊆ V₂ := by unfold K; rwa [cthickening_closure]
  have hinside (b) (hb' : b ∈ Z) (y) (_ : y ∈ S) (hy : intrinsicEDist S b y < E (R * t)) :
      y ∈ K := by
    refine mem_cthickening_of_edist_le y b _ _ (subset_closure (hsub hb').2) ?_
    rw [edist_comm]
    exact (edist_le_intrinsicEDist _ _ _).trans hy.le
  have hcurv (x) (hx : x ∈ S ∩ K) :
      massGauss S x ≤ A₀ ∧ -massGauss S x ≤ 2 * D x ^ 2 + A₀ := by
    obtain ⟨h₁,h₂⟩ := hgauss hb hh hf hell hjet hs (massStationary.of_open ho hp.1 hstat)
      x hx.1 (hu (hp.1 hx.1))
    have h₃ : gapBaseCurvature S x ^ 2 ≤ 2 * D x ^ 2 + 6 * L ^ 2 :=
      tube_ray_defect_graph he hw hd hm (hp.1 hx.1)
    unfold A₀
    exact ⟨by linarith only [h₁,sq_nonneg L],
      by linarith only [(neg_le_abs _).trans (h₂.trans h₃),hA]⟩
  obtain ⟨hcf,hf',hreg,hg⟩ := weight_tilt hs he
    (fun x hx => hw x (hp.1 hx)) (fun x hx => hd x (hp.1 hx)) τ
  have hD := (tube_defect_measurable hs hp.1 he hw hd).1
  refine (tube_ray_sum ht hR hη hsmall (mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0))
    hC.le hshort hs hcf hreg (fun y hy => ⟨hf' y hy,hg y hy⟩) hD hp ho hc
    (hkv.trans hv) hz (hsub.trans inter_subset_left) hinside hcurv).trans ?_
  exact mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right
    (lintegral_mono_set (inter_subset_inter_right S hkv)) _)) _


end RemovableSingularityLean.OneSidedCurvature
