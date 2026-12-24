/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.FieldCollar
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Ring

/-!
# Local derivatives of the extended collar field

§3. Project the ambient representative onto unit tangent
and unit conormal along a retained arc. In these coordinates the
matrix at a zero is exactly the one computed on the original rim.
-/

public section

open Set Metric Filter Topology NormedSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

variable {S Y : Set E3} {u : E3 → ℝ} {γ : ℝ → E3} {R t ε : ℝ} {X η : E3 → E3}
local notation "rad" => (fun y : E3 => dist y 0)

/-- Coordinates of the ambient representative, using the unit velocity
of a boundary arc as the first frame vector. -/
@[expose] noncomputable def collarCoordinates (X η : E3 → E3) (γ : ℝ → E3)
    (p : ℝ × ℝ) : ℝ × ℝ :=
  let Z := collarVector X η (γ p.1, p.2)
  (⟪Z, normalize (deriv γ p.1)⟫, ⟪Z, η (γ p.1)⟫)

/-- The matrix has the two frame components as rows and the boundary
and transverse parameter derivatives as columns. -/
@[expose] noncomputable def collarJacobian (X η : E3 → E3) (γ : ℝ → E3)
    (t a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let D := fderiv ℝ (collarCoordinates X η γ) (t, a)
  !![(D (1, 0)).1, (D (0, 1)).1; (D (1, 0)).2, (D (0, 1)).2]

private theorem conormal_velocity (hs : embedded_surface S)
    (hR : 0 < R) (hc : DifferentiableAt ℝ γ t)
    (he : ∀ᶠ s in 𝓝 t, γ s ∈ S ∧ dist (γ s) 0 = R) :
    ⟪normalize (cutField hs rad (-1) (γ t)), normalize (deriv γ t)⟫ = 0 := by
  obtain ⟨f, hf⟩ := hs _ he.self_of_nhds.1
  obtain ⟨hl, hm⟩ := rim_arc_tangent hc hR he hf
  rw [NormedSpace.normalize, NormedSpace.normalize, real_inner_smul_left,
    real_inner_smul_right, cutField_inner hs he.self_of_nhds.1 hf hl, hm]
  simp

theorem collarCoordinates_on_rim (hs : embedded_surface S) (X : E3 → E3)
    (hR : 0 < R) (hc : ContDiffAt ℝ 2 γ t)
    (he : ∀ᶠ s in 𝓝 t, γ s ∈ S ∧ dist (γ s) 0 = R)
    (hη : ∀ᶠ s in 𝓝 t, ‖η (γ s)‖ = 1 ∧
      η (γ s) = NormedSpace.normalize (cutField hs rad (-1) (γ s))) (a : ℝ) :
    collarCoordinates X η γ =ᶠ[𝓝 (t, a)]
      collar_field (rimComponent X γ) (rimNormalPart hs X ∘ γ) := by
  have ht : Tendsto Prod.fst (𝓝 (t, a)) (𝓝 t) := continuousAt_fst
  filter_upwards [ht.eventually (hc.eventually (by norm_num)), ht.eventually he.eventually_nhds,
    ht.eventually hη] with p hp hm hn
  have hzero : ⟪η (γ p.1), normalize (deriv γ p.1)⟫ = 0 := by
    rw [hn.2]
    exact conormal_velocity hs hR (hp.differentiableAt (by norm_num)) hm
  simp only [collarCoordinates, collarVector, collar_field, rimComponent,
    rimNormalPart, Function.comp_apply, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hn.1, hzero, mul_zero, add_zero, one_pow, mul_one, ← hn.2]

/-- Every new zero has an actual regular boundary arc through its
foot point, and the differential of the extended field in that frame
is nonsingular. -/
theorem boundary_faces.simple_zero {hs : embedded_surface S} {U : E3 × E3 → ℝ} {e : E3}
    (h : boundary_faces hs R (cutField hs (fun y => U (y, e)) ε) η Y)
    (hR : 0 < R) (hr : regular_radius S 0 R) (hε : ε ≠ 0)
    (hX : ∀ y ∈ Y, cutField hs (fun x => U (x, e)) ε y ≠ 0)
    (hη : ∀ y ∈ Y, ‖η y‖ = 1)
    (hN : ∀ x ∈ S ∩ closedBall (0 : E3) R, ContDiffAt ℝ 1 (sphereDiskNormal U) (x, e))
    (hoff : ∀ y ∈ surface_critical S 0 R (fun x => U (x, e)), dist y 0 < R)
    (hsimple : ∀ q ∈ rim_critical S 0 R (fun x => U (x, e)),
      simple_spherical_rim_zero S R U e q.val)
    {z : E3 × ℝ} (hz : z.1 ∈ Y) (hz' : collarVector (cutField hs (fun x => U (x, e)) ε) η z = 0) :
    let X := cutField hs (fun x => U (x, e)) ε
    ∃ (γ : ℝ → E3) (t : ℝ), γ t = z.1 ∧ ContDiffAt ℝ 2 γ t ∧
      deriv γ t ≠ 0 ∧ (∀ᶠ s in 𝓝 t, γ s ∈ Y) ∧
      collarCoordinates X η γ (t, z.2) = 0 ∧
      DifferentiableAt ℝ (collarCoordinates X η γ) (t, z.2) ∧
      (collarJacobian X η γ t z.2).det = deriv (rimComponent X γ) t ∧
      (collarJacobian X η γ t z.2).det ≠ 0 := by
  intro X
  obtain ⟨ha, ⟨q, hq, he⟩, hin, hlocal⟩ := h.zero hX hη hz hz'
  have hsimp : simple_spherical_rim_zero S R U e z.1 := he ▸ hsimple q hq
  obtain ⟨hx, hd⟩ := hlocal.self_of_nhds.1.mp hz
  obtain ⟨γ, t, hγ, hc, hv, hm, hzero, hd', hdet, hn⟩ :=
    hsimp.collar hs hR hr hε (hN _ ⟨hx, mem_closedBall.mpr hd.le⟩) hoff hin
  have ht := hc.continuousAt.tendsto
  rw [hγ] at ht
  have hy : ∀ᶠ s in 𝓝 t, γ s ∈ Y :=
    ((ht.eventually hlocal).and hm).mono fun _ hs => hs.1.1.mpr hs.2
  have heta := ((ht.eventually hlocal).and hy).mono fun s hs =>
    And.intro (hη (γ s) hs.2) (hs.1.2 hs.2)
  have heq := collarCoordinates_on_rim hs X hR hc hm heta (1 / 2)
  refine ⟨γ, t, hγ, hc, hv, hy, ?_⟩
  rw [ha]
  have hdj : collarJacobian X η γ t (1 / 2) =
      collar_matrix (rimComponent X γ) (rimNormalPart hs X ∘ γ) t (1 / 2) := by
    unfold collarJacobian collar_matrix
    rw [heq.fderiv_eq (𝕜 := ℝ)]
  rw [hdj]
  exact ⟨heq.self_of_nhds.trans ((hzero _).mpr rfl), hd'.congr_of_eventuallyEq heq,
    hdet, hdet.trans_ne hn⟩

/-- In the actual parameter coordinates the tangent basis vector is
the velocity, which need not have unit length. -/
@[expose] noncomputable def collarInParameter (X η : E3 → E3) (γ : ℝ → E3)
    (p : ℝ × ℝ) : ℝ × ℝ :=
  (‖deriv γ p.1‖⁻¹ * (collarCoordinates X η γ p).1, (collarCoordinates X η γ p).2)

/-- The non-unit speed changes the determinant by a positive factor
and hence preserves the local index. -/
theorem collarInParameter_det {a : ℝ} (hc : ContDiffAt ℝ 2 γ t) (hv : deriv γ t ≠ 0)
    (hz : collarCoordinates X η γ (t, a) = 0)
    (hd : DifferentiableAt ℝ (collarCoordinates X η γ) (t, a)) :
    let D := fderiv ℝ (collarInParameter X η γ) (t, a)
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      !![(D (1, 0)).1, (D (0, 1)).1; (D (1, 0)).2, (D (0, 1)).2]
    DifferentiableAt ℝ (collarInParameter X η γ) (t, a) ∧
      M.det = ‖deriv γ t‖⁻¹ * (collarJacobian X η γ t a).det ∧
      determinant_sign M.det = determinant_sign (collarJacobian X η γ t a).det := by
  intro D M
  have hc' : ContDiffAt ℝ 1 (deriv γ) t := hc.derivWithin (by norm_num)
  have he : DifferentiableAt ℝ (fun p : ℝ × ℝ => ‖deriv γ p.1‖⁻¹) (t, a) :=
    (((hc'.differentiableAt one_ne_zero).norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).comp
      (t, a) (f := Prod.fst) differentiableAt_fst
  have hh := (he.hasFDerivAt.mul hd.hasFDerivAt.fst).prodMk hd.hasFDerivAt.snd
  have hf : ∀ v, D v = (‖deriv γ t‖⁻¹ * (fderiv ℝ (collarCoordinates X η γ) (t, a) v).1,
      (fderiv ℝ (collarCoordinates X η γ) (t, a) v).2) := by
    intro v
    unfold D collarInParameter
    erw [hh.fderiv]
    simp [hz]
  have hdet : M.det = ‖deriv γ t‖⁻¹ * (collarJacobian X η γ t a).det := by
    simp [M, hf, collarJacobian, Matrix.det_fin_two]
    ring
  refine ⟨hh.differentiableAt, hdet, ?_⟩
  have hp := inv_pos.mpr (norm_pos_iff.mpr hv)
  have hneg (z : ℝ) : ‖deriv γ t‖⁻¹ * z < 0 ↔ z < 0 := by
    simpa only [mul_zero] using
      (show ‖deriv γ t‖⁻¹ * z < ‖deriv γ t‖⁻¹ * 0 ↔ z < 0 from mul_lt_mul_iff_right₀ hp)
  simp only [hdet, determinant_sign, mul_pos_iff_of_pos_left hp, hneg]

end RemovableSingularityLean.FiniteGenus
