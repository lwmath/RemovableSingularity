/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteLocalProjection
public import RemovableSingularityLean.RemovalCriteria.WhiteSection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Single-sheeted boundary graphs

§3. The projection is constructed in coordinates on the
given plane. On the cylinder only the tilt at the inner spherical
section is used. Neither a covering degree nor a local inverse is
assumed. This gives a continuous boundary graph, before the higher
regularity and smallness estimates for the Dirichlet problem.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set NormedSpace FiniteGenus LocalGeometry
open scoped RealInnerProductSpace

local notation "q" => (fun y : E3 => ‖y‖ ^ 2 / 2)
variable {S B : Set E3} {r : ℝ} {n : E3}

/-- A spherical component near a great circle in position and tangent
has one point in each angular direction. -/
theorem white_spherical_graph (hs : embedded_surface S)
    (hB : B ⊆ S ∩ sphere (0 : E3) r) (hc : IsCompact B) (hb : IsConnected B)
    (ho : ∀ x ∈ B, B ∈ 𝓝[S ∩ sphere (0 : E3) r] x)
    (hn : ‖n‖ = 1) (hh : ∀ x ∈ B, |⟪x, n⟫| < ‖x‖ / 2)
    (ht : ∀ x ∈ B, ∀ f, defines_surface_at 2 f S x →
      ∀ v, fderiv ℝ f x v = 0 → ⟪x, v⟫ = 0 → |⟪v, n⟫| ≤ ‖v‖ / 2) :
    ∃ (i : ℂ →ₗᵢ[ℝ] E3) (e : B ≃ₜ Circle),
      (∀ w : E3, ⟪w, n⟫ = 0 ↔ ∃ z, i z = w) ∧
      ∀ x : B, i (e x).val = normalize (x.val - ⟪x.val, n⟫ • n) := by
  have hne (x) (hx : x ∈ B) : x - ⟪x, n⟫ • n ≠ 0 := by
    intro he
    have hu := congrArg norm (sub_eq_zero.mp he)
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs] at hu
    linarith [hh x hx, norm_nonneg x]
  obtain ⟨i, p, hi, hp⟩ := white_circle_coordinates hn hne
  have hl := white_spherical_local_homeomorph hs hB ho hn hi hh ht p hp
  obtain ⟨e, he⟩ := white_projection_degree_one hc hb (hB.trans inter_subset_right) i p hp hl
  exact ⟨i, e, hi, fun x => by rw [he, hp]⟩

private theorem cylinder_tangent (hs : embedded_surface S) {x : E3} (hx : x ∈ S)
    (ht : ‖surfaceProjection hs x n‖ ≤ 1 / 8) {f : E3 → ℝ}
    (hf : defines_surface_at 2 f S x) {v : E3} (hv : fderiv ℝ f x v = 0) :
    |⟪v, n⟫| ≤ ‖v‖ / 2 := by
  have he : ⟪v, n⟫ = ⟪v, surfaceProjection hs x n⟫ := by
    rw [surfaceProjection_of_equation hs hx hf]
    apply sub_eq_zero.mp
    rw [← inner_sub_right, real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero n v (show v ∈ (fderiv ℝ f x).ker from hv)
  rw [he]
  refine (abs_real_inner_le_norm _ _).trans ?_
  nlinarith [norm_nonneg v]

/-- From decay and one small-tilt spherical section, the entire
cylindrical cut of this band has a single continuous height graph. -/
theorem white_boundary_graph (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0}))
    (hdec : Tendsto (fun z => ‖z‖ * gapBaseCurvature S z) (𝓝[S] 0) (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R r : ℝ} {B : Set E3} {n : E3}, 0 < r → 2 * r < δ →
      2 * r < R → R < 1 → surface_critical S 0 R q = ∅ →
      B ⊆ S ∩ sphere (0 : E3) (r / 2) → IsCompact B → IsConnected B →
      (∀ x ∈ B, B ∈ 𝓝[S ∩ sphere (0 : E3) (r / 2)] x) →
      ‖n‖ = 1 → (∀ x ∈ B, ‖surfaceProjection hs x n‖ ≤ 1 / 16) →
      let Y := S ∩ {y | ‖y - ⟪y, n⟫ • n‖ = r}
      let C := {z ∈ Y | ‖z‖ ∈ Icc (r / 2) (2 * r) ∧ ∃ x ∈ B, whiteTravel hs R x z}
      ∃ (i : ℂ →ₗᵢ[ℝ] E3) (e : C ≃ₜ Circle) (w : Circle → ℝ),
        (∀ v : E3, ⟪v, n⟫ = 0 ↔ ∃ z, i z = v) ∧ Continuous w ∧
        ∀ u : Circle, (e.symm u).val = r • i u.val + w u • n := by
  obtain ⟨δ, hδ, hsec⟩ := white_cylinder_section hs hp hdec
  refine ⟨δ, hδ, ?_⟩
  intro R r B n hr hδr hrR hR hz hB hc hb ho hn ht Y C
  obtain ⟨hcc, hcon, hloc⟩ := hsec hr hδr hrR hR hz hB hc hb ho hn ht
  have hy : C ⊆ Y := fun _ h => h.1
  have hnorm (x) (hx : x ∈ C) : ‖x - ⟪x, n⟫ • n‖ = r := (hy hx).2
  obtain ⟨i, p, hi, hproj⟩ := white_circle_coordinates hn (B := C)
    (fun x hx => norm_ne_zero_iff.mp ((hnorm x hx).trans_ne hr.ne'))
  have hl := white_cylindrical_local_homeomorph hs hy (fun x hx => (hloc x hx).1) hn hi
    (fun x hx _ hf _ hv _ => cylinder_tangent hs (hy hx).1 (hloc x hx).2 hf hv) p hproj
  obtain ⟨e, he⟩ := white_cylinder_degree_one hcc hcon hnorm i p hproj hl
  refine ⟨i, e, fun u => ⟪(e.symm u).val, n⟫, hi, by fun_prop, ?_⟩
  intro u
  have hu := hproj (e.symm u)
  rw [← he, e.apply_symm_apply] at hu
  rw [hu, NormedSpace.normalize, hnorm _ (e.symm u).property, smul_smul,
    mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]

end RemovableSingularityLean.RemovalCriteria
