/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.RoundRegular
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tangent vectors on the product collar

§3. Split the representative in the foot plane as a vector
tangent to the edge and a signed speed along the segment. This
identification is continuous and needs no orientation of the surface.
-/

public section

open Set Filter Topology NormedSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

variable {S Y : Set E3} {g f u : E3 → ℝ} {x η v : E3} {c ε : ℝ}

/-- The product components of a vector represented at the foot point. -/
@[expose] noncomputable def collarSplit (η v : E3) : E3 × ℝ :=
  (v - ⟪η, v⟫ • η, ⟪η, v⟫)

theorem collarSplit_recover (η v : E3) :
    (collarSplit η v).1 + (collarSplit η v).2 • η = v :=
  sub_add_cancel _ _

theorem collarSplit_eq_zero : collarSplit η v = 0 ↔ v = 0 := by
  constructor
  · intro h
    simpa [h] using (collarSplit_recover η v).symm
  · rintro rfl
    simp [collarSplit]

theorem collarSplit_normal (h : ‖η‖ = 1) : collarSplit η η = (0, 1) := by
  simp [collarSplit, h]

/-- Every tangent vector in the foot plane gives a vector tangent
to both equations of the edge, plus the transverse speed. -/
theorem collarSplit_tangent (hs : embedded_surface S) (hx : x ∈ S)
    (hf : defines_surface_at 2 f S x) (hn : surfaceProjection hs x (gradient g x) ≠ 0)
    (hv : fderiv ℝ f x v = 0) :
    let n := outerNormal hs g x
    let w := collarSplit n v
    fderiv ℝ f x w.1 = 0 ∧ fderiv ℝ g x w.1 = 0 ∧
      fderiv ℝ g x v = w.2 * fderiv ℝ g x n := by
  intro n w
  obtain ⟨hu, hf', hg', hperp⟩ := outerNormal_outward hs hx hf hn
  let a := fderiv ℝ g x v / fderiv ℝ g x n
  have he : a * fderiv ℝ g x n = fderiv ℝ g x v := div_mul_cancel₀ _ hg'.ne'
  have ht : fderiv ℝ f x (v - a • n) = 0 := by
    rw [map_sub, map_smul, hv, show fderiv ℝ f x n = 0 from hf', smul_zero, sub_zero]
  have hg : fderiv ℝ g x (v - a • n) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, he, sub_self]
  have ho : ⟪n, v - a • n⟫ = 0 := hperp _ ht hg
  have hunit : ‖n‖ = 1 := hu
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hunit,
    one_pow, mul_one, sub_eq_zero] at ho
  change fderiv ℝ f x (v - ⟪n, v⟫ • n) = 0 ∧ fderiv ℝ g x (v - ⟪n, v⟫ • n) = 0 ∧
    fderiv ℝ g x v = ⟪n, v⟫ * fderiv ℝ g x n
  rw [ho]
  exact ⟨ht, hg, he.symm⟩

/-- In the other direction, a product tangent vector gives exactly
its original components after identification at the seam. -/
theorem collarSplit_of_edge (hs : embedded_surface S) (hx : x ∈ S)
    (hf : defines_surface_at 2 f S x) (hn : surfaceProjection hs x (gradient g x) ≠ 0)
    (hv : fderiv ℝ f x v = 0) (hw : fderiv ℝ g x v = 0) (a : ℝ) :
    let n := outerNormal hs g x
    fderiv ℝ f x (v + a • n) = 0 ∧ collarSplit n (v + a • n) = (v, a) := by
  intro n
  obtain ⟨hu, hf', _, hperp⟩ := outerNormal_outward hs hx hf hn
  have hv' : ⟪n, v⟫ = 0 := hperp _ hv hw
  have hu' : ‖n‖ = 1 := hu
  constructor
  · rw [map_add, map_smul, hv, show fderiv ℝ f x n = 0 from hf', smul_zero, add_zero]
  · simp [collarSplit, inner_add_right, hv', real_inner_smul_right, hu']

/-- The extended projected field lies in the tangent plane of the
foot point at every height, including the seam. -/
theorem gluedField_tangent (hs : embedded_surface S) (hx : x ∈ S)
    (hf : defines_surface_at 2 f S x) (hn : surfaceProjection hs x (gradient g x) ≠ 0)
    (u : E3 → ℝ) (ε c a : ℝ) :
    fderiv ℝ f x (gluedField (cutField hs u ε) (outerNormal hs g) c (x, a)) = 0 := by
  have ht := cutField_tangent (u := u) (ε := ε) hs hx hf
  have he := (outerNormal_outward hs hx hf hn).2.1
  by_cases ha : a = 0
  · rw [ha, gluedField_base, seamField, map_smul, ht, smul_zero]
  · rw [gluedField, ite_eq_right (show (x, a).2 ≠ 0 from ha)]
    simp only [collarVector, NormedSpace.normalize, map_add, map_smul, ht, he, smul_zero, add_zero]

/-- On the full closed strip the split field is continuous, has the
same zeros and equals the positive unit speed at the outer edge. -/
theorem collarSplit_strip {X N : E3 → E3}
    (hc : 0 < c) (hb : ∀ x ∈ Y, c ≤ ‖X x‖)
    (hX : ContinuousOn X Y) (hN : ContinuousOn N Y) (hu : ∀ x ∈ Y, ‖N x‖ = 1) :
    let V := fun z : E3 × ℝ => collarSplit (N z.1) (gluedField X N c z)
    ContinuousOn V (Y ×ˢ Icc 0 1) ∧
      (∀ z ∈ Y ×ˢ Icc (0 : ℝ) 1, V z = 0 ↔ collarVector X N z = 0) ∧
      ∀ x ∈ Y, V (x, 1) = (0, 1) := by
  intro V
  have hn := fun x hx => norm_pos_iff.mp (hc.trans_le (hb x hx))
  have hz : ContinuousOn (gluedField X N c) (Y ×ˢ Icc 0 1) :=
    ((collarVector_continuous hX hN hn).mono
      (prod_mono (Subset.refl _) (subset_univ _))).congr fun z hz => gluedField_strip N (hb _ hz.1) _
  have hn' : ContinuousOn (N ∘ Prod.fst) (Y ×ˢ Icc (0 : ℝ) 1) :=
    hN.comp continuousOn_fst (fun _ hz => hz.1)
  have hi := hn'.inner (𝕜 := ℝ) hz
  refine ⟨(hz.sub (hi.smul hn')).prodMk hi, ?_, ?_⟩
  · rintro ⟨x, a⟩ h
    exact collarSplit_eq_zero.trans (by rw [gluedField_strip N (hb x h.1)])
  · intro x hx
    unfold V
    rw [gluedField_outer]
    exact collarSplit_normal (hu _ hx)

end RemovableSingularityLean.FiniteGenus
