/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.FieldCorner
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases

/-!
# Collar coordinates on the outer rim

§3. Use the unit velocity and the normalized projected
radial gradient as the frame along an outer boundary arc. The mixed
regularity of the height suffices to differentiate both components
of the collar field at the inward points.
-/

public section

open Set Metric Filter Topology NormedSpace InnerProductSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

variable {S : Set E3} {u : E3 → ℝ} {γ : ℝ → E3} {R t ε : ℝ}

local notation "rad" => (fun y : E3 => dist y 0)

/-- Normal component in the outward unit conormal along the outer rim. -/
@[expose] noncomputable def rimNormalPart (hs : embedded_surface S) (X : E3 → E3)
    (x : E3) : ℝ :=
  ⟪normalize (X x), normalize (cutField hs rad (-1) x)⟫

private theorem unit_frame_identity {a b n z : E3}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hn : ‖n‖ = 1) (hz : ‖z‖ = 1)
    (hab : ⟪a, b⟫ = 0) (hna : ⟪n, a⟫ = 0) (hnb : ⟪n, b⟫ = 0) (hnz : ⟪n, z⟫ = 0) :
    ⟪z, a⟫ ^ 2 + ⟪z, b⟫ ^ 2 = 1 := by
  let v : Fin 3 → E3 := ![a, b, n]
  have hba : ⟪b, a⟫ = 0 := (real_inner_comm a b).trans hab
  have han : ⟪a, n⟫ = 0 := (real_inner_comm n a).trans hna
  have hbn : ⟪b, n⟫ = 0 := (real_inner_comm n b).trans hnb
  have hzn : ⟪z, n⟫ = 0 := (real_inner_comm n z).trans hnz
  have hv : Orthonormal ℝ v := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [v, ha, hb, hn, hab, hna, hnb, hba, han, hbn]
  have hspan := hv.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
  have he := (OrthonormalBasis.mk hv hspan.ge).sum_sq_inner_left z
  rw [OrthonormalBasis.coe_mk] at he
  simpa [v, Fin.sum_univ_succ, hzn, hz] using he

private theorem inner_normalize_zero {a b : E3} (h : ⟪a, b⟫ = 0) :
    ⟪a, normalize b⟫ = 0 := by
  rw [NormedSpace.normalize, real_inner_smul_right, h, mul_zero]

/-- The two components have unit length, with arbitrary nonzero speed
of the parametrization. -/
theorem rim_components_unit (hs : embedded_surface S) (hR : 0 < R)
    (hr : regular_radius S 0 R) (hc : DifferentiableAt ℝ γ t) (hv : deriv γ t ≠ 0)
    (hm : ∀ᶠ s in 𝓝 t, γ s ∈ S ∧ dist (γ s) 0 = R)
    (hX : cutField hs u ε (γ t) ≠ 0) :
    let X := cutField hs u ε
    rimComponent X γ t ^ 2 + rimNormalPart hs X (γ t) ^ 2 = 1 := by
  intro X
  obtain ⟨hy, hd⟩ := hm.self_of_nhds
  obtain ⟨ν, _, he⟩ := local_projection_normal hs hy
  obtain ⟨hν, _, f, hf, ht⟩ := he.self_of_nhds hy
  obtain ⟨hl, hm'⟩ := rim_arc_tangent hc hR hm hf
  have hb := (rim_radial_regular hs hR hr hy hd).2
  refine unit_frame_identity (norm_normalize hv) (norm_normalize hb) hν (norm_normalize hX)
    ?_ (inner_normalize_zero (ht _ hl))
    (inner_normalize_zero (ht _ (cutField_tangent hs hy hf)))
    (inner_normalize_zero (ht _ (cutField_tangent hs hy hf)))
  rw [real_inner_comm]
  apply inner_normalize_zero
  rw [NormedSpace.normalize, real_inner_smul_left, cutField_inner hs hy hf hl, hm']
  simp

private theorem normalize_along {f : ℝ → E3} (hc : ContDiffAt ℝ 1 f t) (hn : f t ≠ 0) :
    ContDiffAt ℝ 1 (NormedSpace.normalize ∘ f) t :=
  (((contDiffAt_norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id).comp t hc

theorem rimNormalPart_contDiffAt (hs : embedded_surface S) (hR : 0 < R)
    (hr : regular_radius S 0 R) (hc : ContDiffAt ℝ 1 γ t)
    (hm : ∀ᶠ s in 𝓝 t, γ s ∈ S ∧ dist (γ s) 0 = R)
    (hN : ContDiffAt ℝ 1 (NormedSpace.normalize ∘ gradient u) (γ t))
    (hX : cutField hs u ε (γ t) ≠ 0) :
    ContDiffAt ℝ 1 (rimNormalPart hs (cutField hs u ε) ∘ γ) t := by
  obtain ⟨hy, hd⟩ := hm.self_of_nhds
  obtain ⟨hc', hb⟩ := rim_radial_regular hs hR hr hy hd
  have hy' := hm.mono fun _ h => h.1
  exact (normalize_along (cutField_contDiffAt_arc (ε := ε) hs hc hy' hN) hX).inner ℝ
    (normalize_along (cutField_contDiffAt_arc (ε := -1) hs hc hy' hc') hb)

/-- Local matrix of the collar extension over an inward point. The
boundary parameter can be chosen from the simple rim theorem itself. -/
theorem simple_spherical_rim_zero.collar {U : E3 × E3 → ℝ} {e x : E3}
    (h : simple_spherical_rim_zero S R U e x)
    (hs : embedded_surface S) (hR : 0 < R) (hr : regular_radius S 0 R) (hε : ε ≠ 0)
    (hN : ContDiffAt ℝ 1 (sphereDiskNormal U) (x, e))
    (hoff : ∀ y ∈ surface_critical S 0 R (fun z => U (z, e)), dist y 0 < R)
    (hin : rimNormalPart hs (cutField hs (fun y => U (y, e)) ε) x = -1) :
    let X := cutField hs (fun y => U (y, e)) ε
    ∃ (γ : ℝ → E3) (t : ℝ), γ t = x ∧ ContDiffAt ℝ 2 γ t ∧
      deriv γ t ≠ 0 ∧ (∀ᶠ s in 𝓝 t, γ s ∈ S ∧ dist (γ s) 0 = R) ∧
      let T := rimComponent X γ
      let N := rimNormalPart hs X ∘ γ
      (∀ a, collar_field T N (t, a) = 0 ↔ a = 1 / 2) ∧
      DifferentiableAt ℝ (collar_field T N) (t, 1 / 2) ∧
      (collar_matrix T N t (1 / 2)).det = deriv T t ∧ deriv T t ≠ 0 := by
  intro X
  obtain ⟨hX, γ, t, rfl, hc, hv, he, hz, hd, hn⟩ := h.projected hs hR hε hN hoff
  refine ⟨γ, t, rfl, hc, hv, he, ?_⟩
  intro T N
  have hunit : T t ^ 2 + N t ^ 2 = 1 :=
    rim_components_unit hs hR hr (hc.differentiableAt (by norm_num)) hv he hX
  have hzero (a : ℝ) : collar_field T N (t, a) = 0 ↔ a = 1 / 2 := by
    rw [show collar_field T N (t, a) = 0 ↔ T t = 0 ∧ N t = -1 ∧ a = 1 / 2 from
      Prod.ext_iff.trans (collar_zero_iff hunit)]
    exact ⟨fun h => h.2.2, fun ha => ⟨hz, hin, ha⟩⟩
  have hNC : ContDiffAt ℝ 1 (NormedSpace.normalize ∘ gradient (fun y => U (y, e))) (γ t) :=
    hN.comp _ (f := fun y => (y, e)) (contDiffAt_id.prodMk contDiffAt_const)
  have hNd := rimNormalPart_contDiffAt hs hR hr (hc.of_le (by norm_num)) he hNC hX
  obtain ⟨hd', he'⟩ := collar_matrix_at_zero hd (hNd.differentiableAt one_ne_zero)
    hunit ((hzero _).mpr rfl)
  exact ⟨hzero, hd', he', hn⟩

end RemovableSingularityLean.FiniteGenus
