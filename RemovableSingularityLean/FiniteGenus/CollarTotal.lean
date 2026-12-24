/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.CollarCharts
public import RemovableSingularityLean.FiniteGenus.CollarTangent
public import RemovableSingularityLean.FiniteGenus.RoundExtension
public import RemovableSingularityLean.FiniteGenus.RoundHomeo
public import RemovableSingularityLean.FiniteGenus.RoundRetract

/-!
# The rounded surface with its extended field

§3. Use a single scale for the homeomorphism, the collar,
and the zero count. The signed sum is taken on the zero set of the
actual continuous field. Identifying that sum with Euler characteristic
still requires the index theorem.
-/

public section

open Set Metric Topology ContinuousMap

namespace RemovableSingularityLean.FiniteGenus

variable {S : Set E3} {u : E3 → ℝ} {t R : ℝ}

local notation "W" => (S ⊓ closedBall (0 : E3) R : Set E3)
local notation "B" => rim_critical S 0 R u
local notation "Z" => surface_critical S 0 R u
local notation "K" => (Set.ofPred fun x : E3 => x ∈ Z ∧ t ≤ u x)

private theorem sign_sum_on_union {A : Set E3} {C F : Set (E3 × ℝ)} {b : ℕ}
    (ha : A.Finite) (hc : C.Finite) (hb : C.ncard ≤ b)
    (he : F = (fun x => (x, (0 : ℝ))) '' A ∪ C)
    (hd : Disjoint ((fun x => (x, (0 : ℝ))) '' A) C) :
    ∃ h : F.Finite, ∀ J : E3 × ℝ → ℝ, (∀ x ∈ A, J (x, 0) < 0) →
      (∑ z ∈ h.toFinset, determinant_sign (J z)) ≤ (b : ℤ) - A.ncard := by
  classical
  subst F
  let i := fun x : E3 => (x, (0 : ℝ))
  have hi : Function.Injective i := fun _ _ h => congrArg Prod.fst h
  have hf := ha.image i
  refine ⟨hf.union hc, ?_⟩
  intro J hJ
  have hn := sum_negative_signs (J := J) hf (by
    rintro _ ⟨x, hx, rfl⟩
    exact hJ x hx)
  rw [ncard_image_of_injective _ hi] at hn
  have hC : ∑ z ∈ hc.toFinset, determinant_sign (J z) ≤ (b : ℤ) := by
    calc
      _ ≤ ∑ _z ∈ hc.toFinset, (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro z _
        unfold determinant_sign
        split_ifs <;> norm_num
      _ = (C.ncard : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one,
        ncard_eq_toFinset_card _ hc]
      _ ≤ _ := Int.ofNat_le.mpr hb
  rw [Finite.toFinset_union hf hc, Finset.sum_union (Finite.disjoint_toFinset.mpr hd), hn]
  omega

/-- At every small enough rounding scale, the attached surface is
homotopy equivalent to the original superlevel. Its chart boundary is
the outer rim of the strip. Its continuous field splits there as the
positive unit speed, and the total sign bound holds on its finite zero
set for any determinant assignment negative on the retained saddles. -/
theorem collared_superlevel (hs : embedded_surface S)
    (h0 : (0 : E3) ∉ S) (hR : 0 < R) (hr : regular_radius S 0 R)
    (ht : regular_height S 0 R u t) (hc : IsCompact (superlevel S 0 R u t))
    (hu : ∀ x ∈ W, ContDiffAt ℝ 1 u x)
    (hN : ∀ x ∈ W, ContDiffAt ℝ 1 (NormedSpace.normalize ∘ gradient u) x)
    (hoff : ∀ x ∈ Z, dist x 0 < R) (hb : (B).Finite) (hk : (K).Finite) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d →
      let X := cutField hs u 1
      let g := roundedCut u t R δ
      let D := {x ∈ S | g x ≤ 0}
      let Y := {x ∈ S | g x = 0}
      let M := collaredCut D Y
      let η := outerNormal hs g
      IsCompact M ∧ Nonempty ((superlevel S 0 R u t) ≃ₕ M) ∧
      (∃ C : ChartedSpace (EuclideanHalfSpace 2) M, ∀ b ∈ C.atlas,
        ∀ w ∈ b.source, (b w).val 0 = 0 ↔ w.val.2 = 1) ∧
      boundary_faces hs R X η Y ∧
      (∀ x ∈ Y, X x ≠ 0 ∧ ‖η x‖ = 1) ∧ (∀ x ∈ K, g x < 0) ∧
      ∃ c : ℝ, 0 < c ∧ (∀ x ∈ Y, c < ‖X x‖) ∧
        let V := gluedField X η c
        let U := fun z : E3 × ℝ => collarSplit (η z.1) (V z)
        ContinuousOn V M ∧ ContinuousOn U (Y ×ˢ Icc 0 1) ∧
        (∀ x ∈ Y, U (x, 1) = (0, 1)) ∧
        (∀ z ∈ Y ×ˢ Icc (0 : ℝ) 1, ∀ f, defines_surface_at 2 f S z.1 →
          fderiv ℝ f z.1 (U z).1 = 0 ∧ fderiv ℝ g z.1 (U z).1 = 0) ∧
        ∃ h : {z ∈ M | V z = 0}.Finite, ∀ J : E3 × ℝ → ℝ, (∀ x ∈ K, J (x, 0) < 0) →
          (∑ z ∈ h.toFinset, determinant_sign (J z)) ≤ ((B).ncard : ℤ) - (K).ncard := by
  obtain ⟨d, hd, hfield⟩ := exists_collared_cut hs h0 hR hr ht hc hu hN hoff hb
  obtain ⟨r, hr', hhomeo⟩ := exists_rounding_homeomorph hs h0 hr hu ht hc
  refine ⟨min d r, lt_min hd hr', ?_⟩
  intro δ hδ hsmall X g D Y M η
  obtain ⟨e, _⟩ := hhomeo δ hδ (le_min_iff.mp hsmall).2
  obtain ⟨_, _, hcomp, _, _, hfaces, hn, hstrict, hC, hbound,
    c, hpos, hcut, hcont, _, he, hdis⟩ := hfield δ hδ (le_min_iff.mp hsmall).1
  have hyd : Y ⊆ D := fun _ h => ⟨h.1, h.2.le⟩
  have hw : D ⊆ W := fun _ hx => (roundedCut_subset hδ hx).1
  have hg (x) (hx : x ∈ D) : ContDiffAt ℝ 1 g x :=
    roundedCut_contDiffAt (hu _ (hw hx)) (fun he => h0 (he ▸ hx.1))
  have hgrad (x) (hx : x ∈ Y) : surfaceProjection hs x (gradient g x) ≠ 0 := by
    intro hz
    have hh : η x = 0 := by simp [η, outerNormal, hz]
    have hunit : ‖η x‖ = 1 := (hn x hx).2.1
    simp [hh] at hunit
  have hX : ContinuousOn X Y := fun x hx =>
    (cutField_contDiffWithinAt (ε := 1) hs hx.1 (hN x (hw (hyd hx)))).continuousWithinAt.mono
      (fun _ h => h.1)
  have heta : ContinuousOn η Y := fun x hx =>
    (outerNormal_continuousWithinAt hs hx.1 (hg _ (hyd hx)) (hgrad x hx)).mono (fun _ h => h.1)
  obtain ⟨hsplit, _, hout⟩ := collarSplit_strip hpos (fun x hx => (hcut x hx).le) hX heta
    (fun x hx => (hn x hx).2.1)
  refine ⟨hcomp, ⟨e.toHomotopyEquiv.trans (collaredCutEquiv hyd)⟩,
    charted_collaredCut hs hg hgrad, hfaces, fun x hx => ⟨(hn x hx).1, (hn x hx).2.1⟩,
    fun x hx => hstrict x hx.1 hx.2, c, hpos, hcut, hcont, hsplit, hout, ?_,
    sign_sum_on_union hk hC hbound he hdis⟩
  rintro ⟨x, a⟩ hz f hf
  have hx : x ∈ Y := hz.1
  have ht' := gluedField_tangent hs hx.1 hf (hgrad _ hx) u 1 c a
  exact ⟨(collarSplit_tangent hs hx.1 hf (hgrad _ hx) ht').1,
    (collarSplit_tangent hs hx.1 hf (hgrad _ hx) ht').2.1⟩

end RemovableSingularityLean.FiniteGenus
