/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.RoundExtension
public import RemovableSingularityLean.FiniteGenus.FieldSum

/-!
# Local determinants for the glued field

§3. Compute the signs in the original projection charts at
height zero and in the actual product parameters at positive height.
-/

public section

open Set Metric Filter Topology NormedSpace InnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {S : Set E3} {p : E3} {R : ℝ} {u : E3 → ℝ} {ℓ : ℝ → E3 → ℝ}

local notation "Z" => surface_critical S p R u

/-- The projection charts can be fixed before the choice of sign,
cutoff and collar normal. At every retained critical point the
modified field at height zero has negative determinant. -/
theorem gluedField_interior_charts (hs : embedded_surface S)
    (hu : ∀ x ∈ Z, ContDiffAt ℝ 1 u x)
    (hgrad : ∀ x ∈ Z, gradient u x ≠ 0)
    (hN : ∀ x ∈ Z, ContDiffAt ℝ 1 (NormedSpace.normalize ∘ gradient u) x)
    (hgraph : ∀ x ∈ Z, ∀ᶠ y in 𝓝 x, ℓ (u y) y = 0)
    (hℓ : ∀ x ∈ Z, ContDiffAt ℝ 2 (ℓ (u x)) x)
    (hc : ∀ x ∈ Z, ContDiffAt ℝ 1 (fun z : E3 × ℝ => ℓ z.2 z.1) (x, u x))
    (ht : ∀ x ∈ Z, fderiv ℝ (fun z : E3 × ℝ => ℓ z.2 z.1) (x, u x) (0, 1) < 0)
    (hd : ∀ x ∈ Z, DifferentiableAt ℝ
      (fun z : E3 × ℝ => fderiv ℝ (ℓ z.2) z.1) (x, u x))
    (hhess : ∀ x ∈ Z, ∃ (n : E3) (φ : Plane → E3) (e : Module.Basis (Fin 2) ℝ Plane),
      normal_chart S x n φ ∧ (Matrix.of fun i j =>
        fderiv ℝ (fderiv ℝ (ℓ (u x) ∘ φ)) 0 (e i) (e j)).det < 0) :
    ∃ (φ : E3 → Plane → E3) (Q : E3 → E3 →L[ℝ] Plane),
      (∀ x ∈ Z, (∃ n, normal_chart S x n (φ x)) ∧
        (∀ᶠ a in 𝓝 0, Q x (φ x a - x) = a) ∧
        ∀ᶠ y in 𝓝 x, y ∈ S → φ x (Q x (y - x)) = y) ∧
      ∀ ε : ℝ, ε ≠ 0 → ∀ c : ℝ, 0 < c → ∀ η : E3 → E3,
        let V := gluedField (cutField hs u ε) η c
        ∀ x ∈ Z, let Y := fun a => Q x (V (φ x a, 0))
                 Y 0 = 0 ∧ ContDiffAt ℝ 1 Y 0 ∧ (fderiv ℝ Y 0).det < 0 := by
  obtain ⟨φ, Q, hφ, hdet⟩ :=
    cutField_interior_sum hs hu hgrad hN hgraph hℓ hc ht hd hhess
  refine ⟨φ, Q, hφ, ?_⟩
  intro ε hε c hc' η V x hx Y
  obtain ⟨_, hchart⟩ := (hφ x hx).1
  obtain ⟨_, hdiff, hneg⟩ := (hdet ε hε).1 x hx
  let X := cutField hs u ε
  have hzero : X (φ x 0) = 0 := by
    rw [hchart.2.1]
    exact (cutField_zero_iff hs hx.1 hε).mpr hx
  have hcomp : ContinuousAt (X ∘ φ x) 0 := by
    have hX : ContinuousWithinAt X S x :=
      (cutField_contDiffWithinAt (ε := ε) hs hx.1.1 (hN x hx)).continuousWithinAt
    have ht' : Tendsto (φ x) (𝓝 0) (𝓝[S] x) := by
      apply tendsto_nhdsWithin_iff.mpr
      have hh := hchart.2.2.1.continuousAt.tendsto
      rw [hchart.2.1] at hh
      exact ⟨hh, hchart.2.2.2.1⟩
    change Tendsto (X ∘ φ x) (𝓝 0) (𝓝 (X (φ x 0)))
    rw [hchart.2.1]
    exact hX.tendsto.comp ht'
  have he : Y = Q x ∘ seamField X c ∘ φ x := by
    funext a
    exact congrArg (Q x) (gluedField_base X η c (φ x a))
  rw [he]
  exact seamField_det_neg hc' hcomp hzero hdiff hneg

variable {ε c : ℝ} {Y : Set E3} {η : E3 → E3}

/-- In a product chart at a new zero the determinant has the sign
of the original tangential derivative, with the speed factor of
the chosen parameter explicitly retained. -/
theorem boundary_faces.product_zero_det {hs : embedded_surface S} {U : E3 × E3 → ℝ} {e : E3}
    (h : boundary_faces hs R (cutField hs (fun y => U (y, e)) ε) η Y)
    (hR : 0 < R) (hr : regular_radius S 0 R) (hε : ε ≠ 0)
    (hX : ∀ y ∈ Y, cutField hs (fun x => U (x, e)) ε y ≠ 0)
    (hη : ∀ y ∈ Y, ‖η y‖ = 1)
    (hN : ∀ x ∈ S ∩ closedBall (0 : E3) R, ContDiffAt ℝ 1 (sphereDiskNormal U) (x, e))
    (hoff : ∀ y ∈ surface_critical S 0 R (fun x => U (x, e)), dist y 0 < R)
    (hsimple : ∀ q ∈ rim_critical S 0 R (fun x => U (x, e)),
      simple_spherical_rim_zero S R U e q.val)
    {z : E3 × ℝ} (hz : z.1 ∈ Y) (ha : z.2 ≠ 0)
    (hz' : gluedField (cutField hs (fun x => U (x, e)) ε) η c z = 0) :
    let X := cutField hs (fun x => U (x, e)) ε
    z.2 = 1 / 2 ∧ ∃ (γ : ℝ → E3) (t : ℝ), γ t = z.1 ∧ ContDiffAt ℝ 2 γ t ∧
      deriv γ t ≠ 0 ∧ (∀ᶠ s in 𝓝 t, γ s ∈ Y) ∧
      let F := collarInParameter X η γ
      let D := fderiv ℝ F (t, z.2)
      let M : Matrix (Fin 2) (Fin 2) ℝ :=
        !![(D (1, 0)).1, (D (0, 1)).1; (D (1, 0)).2, (D (0, 1)).2]
      F (t, z.2) = 0 ∧ DifferentiableAt ℝ F (t, z.2) ∧ M.det ≠ 0 ∧
        M.det = ‖deriv γ t‖⁻¹ * deriv (rimComponent X γ) t ∧
        determinant_sign M.det = determinant_sign (deriv (rimComponent X γ) t) := by
  intro X
  rw [gluedField, ite_eq_right ha] at hz'
  obtain ⟨γ, t, hγ, hc, hv, hy, hz0, hd, he, hn⟩ :=
    h.simple_zero hR hr hε hX hη hN hoff hsimple hz hz'
  obtain ⟨hd', he', hs'⟩ := collarInParameter_det hc hv hz0 hd
  refine ⟨(h.zero hX hη hz hz').1, γ, t, hγ, hc, hv, hy, ?_⟩
  intro F D M
  refine ⟨?_, hd', he'.trans_ne (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hv)) hn),
    he'.trans (congrArg (‖deriv γ t‖⁻¹ * ·) he), hs'.trans (congrArg determinant_sign he)⟩
  simp [F, X, collarInParameter, hz0]

end RemovableSingularityLean.FiniteGenus
