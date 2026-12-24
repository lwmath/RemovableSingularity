/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherCovariant
public import RemovableSingularityLean.OneSidedCurvature.WeakShape
import RemovableSingularityLean.OneSidedCurvature.WeakMixed

/-!
# Weak Codazzi on a graph disk

§4. The same choice of weak partials realizes all
eight product identities and the covariant symmetry almost everywhere.
Only the unit normal needs weak second partials.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric MeasureTheory Set LocalGeometry Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "B" => ball (0 : Plane)
local notation "μ" => fun t : ℝ => volume.restrict (B t)

variable {r R : ℝ} {q : ℝ≥0∞} {N X : Plane → E3} {E : Fin 2 → Plane → E3}
    {h : Fin 2 → Fin 2 → Plane → E3}

/-- Compute the covariant derivative from actual weak derivatives of
the entries in any C¹ orthonormal tangent frame. The fixed projection
Q inverts the graph differential on the tangent plane. -/
theorem higher_weak_codazzi (hr : r < R) (hp : 1 ≤ q)
    (hx : ∀ x ∈ B R, ContDiffAt ℝ 2 X x) (hν : ∀ x ∈ B R, ContDiffAt ℝ 1 N x)
    (hn : ∀ x ∈ B R, ‖N x‖ = 1) (ht : ∀ x ∈ B R, ∀ v, ⟪N x,D X x v⟫ = 0)
    (hLp : ∀ i j, MemLp (h i j) q (μ r))
    (hw : ∀ i j, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B r →
      (∫ x in B r, ψ x • h i j x) = -(∫ x in B r, D ψ x (e j) • D N x (e i)))
    (Q : E3 →L[ℝ] Plane) (hq : ∀ x ∈ B R, ∀ v, Q (D X x v) = v)
    (hd : ∀ i, ∀ x ∈ B R, ContDiffAt ℝ 1 (E i) x)
    (he : ∀ x ∈ B R, Orthonormal ℝ (fun i => E i x))
    (hE : ∀ x ∈ B R, ∀ i, ⟪N x,E i x⟫ = 0) :
    let A := higherChartShape Q N E
    ∃ dA : Plane → Fin 2 → Mat,
      (∀ k i j, MemLp (fun x => dA x k i j) q (μ r) ∧
        ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B r →
        (∫ x in B r, dA x k i j * φ x) = -(∫ x in B r, A x i j * D φ x (e k))) ∧
      ∀ᵐ x ∂(μ r), ∀ m i j,
        higherCovariant (A x) (dA x) E x (Q (E m x)) i j =
          higherCovariant (A x) (dA x) E x (Q (E i x)) m j := by
  intro A
  refine ⟨fun x => higherShapePartial Q N E x (fun i j => h i j x), ?_, ?_⟩
  · intro k i j
    exact weak_shape_entry hr hp hν hLp hw Q (hd i) (hd j) k
  filter_upwards [ae_restrict_mem measurableSet_ball, weak_mixed_symmetry hr hp hν hLp hw]
    with x hx' hs
  have hxR := ball_subset_ball hr.le hx'
  have hu := isOpen_ball.mem_nhds hxR
  have hinj : Function.Injective (D X x) := Function.LeftInverse.injective (hq x hxR)
  have heq (i) : D X x (Q (E i x)) = E i x := by
    obtain ⟨v,hv⟩ := (jo_patch_range (hn x hxR) hinj (ht x hxR) _).mp (hE x hxR i)
    rw [← hv, hq x hxR]
  exact higher_shape_codazzi (eventually_of_mem hu hn) ((hν x hxR).differentiableAt one_ne_zero)
    (fun i => (hd i x hxR).differentiableAt one_ne_zero) (he x hxR) (eventually_of_mem hu hE)
    (hx x hxR) (eventually_of_mem hu ht) heq _ hs

end RemovableSingularityLean.OneSidedCurvature
