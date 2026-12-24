/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.RoundRegular
public import RemovableSingularityLean.FiniteGenus.FieldCoordinates

/-!
# The collar field for an actual regular height cut

§3. Combine the two regular margins, the explicit rounding
and the normalization at the seam. The count on the new part is
bounded by the number of critical points of the original rim.
-/

public section

open Set Metric Filter Topology NormedSpace

namespace RemovableSingularityLean.FiniteGenus

variable {S : Set E3} {u : E3 → ℝ} {t R δ : ℝ}

local notation "W" => (S ⊓ closedBall (0 : E3) R : Set E3)
local notation "B" => rim_critical S 0 R u
local notation "Z" => surface_critical S 0 R u

/-- At every small rounding scale, with no bound on ends and no
choice of a global normal to the surface, we have a continuous
outward field and the exact disjoint decomposition of its zeros. -/
theorem exists_collared_cut (hs : embedded_surface S)
    (h0 : (0 : E3) ∉ S) (hR : 0 < R) (hr : regular_radius S 0 R)
    (ht : regular_height S 0 R u t) (hc : IsCompact (superlevel S 0 R u t))
    (hu : ∀ x ∈ W, ContDiffAt ℝ 1 u x)
    (hN : ∀ x ∈ W, ContDiffAt ℝ 1 (NormedSpace.normalize ∘ gradient u) x)
    (hoff : ∀ x ∈ Z, dist x 0 < R) (hb : (B).Finite) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d →
      let X := cutField hs u 1
      let g := roundedCut u t R δ
      let D := {x ∈ S | g x ≤ 0}
      let Y := {x ∈ S | g x = 0}
      let η := outerNormal hs g
      let A := (fun x => (x, (0 : ℝ))) '' {x ∈ Z | t ≤ u x}
      let C := {z : E3 × ℝ | z.1 ∈ Y ∧ collarVector X η z = 0}
      IsCompact D ∧ IsCompact Y ∧ IsCompact (collaredCut D Y) ∧
      Nonempty (ChartedSpace (EuclideanHalfSpace 2) D) ∧ Nonempty (ChartedSpace ℝ Y) ∧
      boundary_faces hs R X η Y ∧
      (∀ x ∈ Y, X x ≠ 0 ∧ ‖η x‖ = 1 ∧ 0 < fderiv ℝ g x (η x)) ∧
      (∀ x ∈ Z, t ≤ u x → g x < 0) ∧
      C.Finite ∧ C.ncard ≤ (B).ncard ∧
      ∃ c : ℝ, 0 < c ∧ (∀ x ∈ Y, c < ‖X x‖) ∧
        ContinuousOn (gluedField X η c) (collaredCut D Y) ∧
        (∀ x ∈ Y, gluedField X η c (x, 1) = η x) ∧
        {z ∈ collaredCut D Y | gluedField X η c z = 0} = A ∪ C ∧ Disjoint A C := by
  obtain ⟨d, hd, hwidth⟩ := rounded_boundary_faces hs h0 hR hr ht hc hu hN hoff
  refine ⟨d, hd, ?_⟩
  intro δ hδ hsmall X g D Y η A C
  obtain ⟨hn, hfaces, hstrict⟩ := hwidth δ hδ hsmall
  have hd' : IsCompact D := compact_roundedCut hδ h0 hc hu
  have hsub : D ⊆ superlevel S 0 R u t := roundedCut_subset hδ
  have hw : D ⊆ W := fun x hx => (hsub hx).1
  have hyd : Y ⊆ D := fun _ h => ⟨h.1, h.2.le⟩
  have hys : Y ⊆ S := fun _ h => h.1
  have hg (x) (hx : x ∈ D) : ContDiffAt ℝ 1 g x :=
    roundedCut_contDiffAt (hu _ (hw hx)) (fun he => h0 (he ▸ hx.1))
  have hgrad (x) (hx : x ∈ Y) : surfaceProjection hs x (gradient g x) ≠ 0 := (hn x hx).2
  have hy : IsCompact Y := compact_sublevel_edge hd' hg
  have hX (x) (hx : x ∈ Y) : X x ≠ 0 := (hn x hx).1
  have hη (x) (hx : x ∈ Y) : ‖η x‖ = 1 := norm_normalize (hgrad x hx)
  have hxD : ContinuousOn X D := fun x hx =>
    (cutField_contDiffWithinAt (ε := 1) hs hx.1 (hN x (hw hx))).continuousWithinAt.mono
      (fun _ h => h.1)
  have heta : ContinuousOn η Y := fun x hx =>
    (outerNormal_continuousWithinAt hs hx.1 (hg _ (hyd hx)) (hgrad x hx)).mono hys
  have hfaces' : boundary_faces hs R X η Y := hfaces
  obtain ⟨hcd, hcy⟩ := charted_sublevel_and_edge hs hg hgrad
  obtain ⟨hf, hle⟩ := hfaces'.collar_bound hX hη hb
  obtain ⟨c, hc', hsmall'⟩ := exists_seam_scale hy (hxD.mono hyd) hX
  have hsmall'' (x) (hx : x ∈ Y) := (hsmall' x hx).le
  refine ⟨hd', hy, collaredCut_compact hd' hy, hcd, hcy, hfaces', ?_, hstrict, hf, hle,
    c, hc', hsmall', gluedField_continuous hd' hy hyd hc' hsmall'' hxD heta,
    fun x _ => gluedField_outer X η c x, ?_⟩
  · intro x hx
    obtain ⟨f, hf⟩ := hs _ hx.1
    exact ⟨hX _ hx, hη _ hx, (outerNormal_outward hs hx.1 hf (hgrad _ hx)).2.2.1⟩
  · have he : {x ∈ D | X x = 0} = {x ∈ Z | t ≤ u x} := by
      ext x
      constructor
      · rintro ⟨hx, hx'⟩
        exact ⟨(cutField_zero_iff hs (hw hx) one_ne_zero).mp hx', (hsub hx).2⟩
      · rintro ⟨hx, hx'⟩
        exact ⟨⟨hx.1.1, (hstrict x hx hx').le⟩, (cutField_zero_iff hs hx.1 one_ne_zero).mpr hx⟩
    have hh := gluedField_zeros (D := D) hc' hsmall'' hη
    rw [he] at hh
    exact hh

end RemovableSingularityLean.FiniteGenus
