/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.GenericSaddles
public import RemovableSingularityLean.FiniteGenus.FieldIndex
public import RemovableSingularityLean.FiniteGenus.IndexEstimate
import Mathlib.Tactic.Choose

/-!
# Interior index sum for all regular truncations

§3. Use the fixed-leaf Hessians from the generic saddle
theorem. The graph coordinates and their inverses can be chosen once,
independently of the sign of the field and the level of the cut.
-/

public section

open Set Metric Filter Topology NormedSpace InnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {S : Set E3} {p : E3} {R : ℝ} {u : E3 → ℝ} {ℓ : ℝ → E3 → ℝ}

local notation "Z" => surface_critical S p R u

/-- All the local indices are computed from the actual projected
field in coordinates on the surface. The same computation works on
any finite part of the punctured critical set. -/
theorem cutField_interior_sum (hs : embedded_surface S)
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
      ∀ ε : ℝ, ε ≠ 0 →
        let Y := fun x => Q x ∘ cutField hs u ε ∘ φ x
        (∀ x ∈ Z, Y x 0 = 0 ∧ ContDiffAt ℝ 1 (Y x) 0 ∧ (fderiv ℝ (Y x) 0).det < 0) ∧
        ∀ A ⊆ Z, ∀ hA : A.Finite,
          ∑ x ∈ hA.toFinset, determinant_sign (fderiv ℝ (Y x) 0).det = -(A.ncard : ℤ) := by
  classical
  let _ : Nonempty (Module.Basis (Fin 2) ℝ Plane) :=
    ⟨(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis⟩
  choose! n φ e hφ hdet using hhess
  choose! Q hQ hinv using fun x hx => (hφ x hx).2.2.2.2.1
  refine ⟨φ, Q, fun x hx => ⟨⟨_, hφ x hx⟩, hQ x hx, hinv x hx⟩, ?_⟩
  intro ε hε Y
  have h : ∀ x ∈ Z, Y x 0 = 0 ∧ ContDiffAt ℝ 1 (Y x) 0 ∧ (fderiv ℝ (Y x) 0).det < 0 := by
    intro x hx
    obtain ⟨he, hn⟩ := leaf_conormal_near (f := u) (L := ℓ) (hu x hx) (hgrad x hx)
      (hc x hx) (ht x hx) (hgraph x hx)
    exact (hφ x hx).cutField_det_neg (ℓ := ℓ) hs hx (hQ x hx) hε
      ((hu x hx).differentiableAt one_ne_zero) (hN x hx) (hℓ x hx)
      ((toDual ℝ E3).symm.toContinuousLinearEquiv.differentiableAt.comp _ (hd x hx))
      hn he (e x) (hdet x hx)
  exact ⟨h, fun _ hsub hA => sum_negative_signs (J := fun x => (fderiv ℝ (Y x) 0).det)
    hA fun x hx => (h x (hsub hx)).2.2⟩

end RemovableSingularityLean.FiniteGenus
