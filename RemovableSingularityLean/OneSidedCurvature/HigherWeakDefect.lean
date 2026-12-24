/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherCovariantTensor
public import RemovableSingularityLean.OneSidedCurvature.HigherWeakEntries
import Mathlib.Tactic.Linarith

/-!
# The first-order error for the two weak derivatives

§4. The same coordinate partials enter the product
rule, the infinitesimal rotation of the frame and the defect bound.
All quantitative bounds on covariant coefficients are in orthonormal
directions, independently of the size of the shape derivatives.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Filter Topology MeasureTheory Metric Set
open scoped ENNReal ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Ω" => ball (0 : Plane)
local notation "K" => closedBall (0 : Plane)
local notation "μ" => fun t : ℝ => volume.restrict (Ω t)

variable {r R M : ℝ} {q : ℝ≥0∞}
    {E : Fin 2 → Plane → E3} {P A : Plane → Mat} {H : Plane → ℝ}
    {dA : Plane → Fin 2 → Mat}

/-- Evaluate the partials of a scalar field on the lifted tangent vectors. -/
@[expose] noncomputable def higherComponents (v : Fin 2 → Plane) (da : Fin 2 → ℝ) :
    Fin 2 → ℝ := fun m => ∑ k, (e).repr (v m) k * da k

theorem higher_weak_defect (hr : r < R) (hp : 1 ≤ q) (hm : 0 ≤ M)
    (Q : E3 →L[ℝ] Plane)
    (hd : ∀ i, ∀ x ∈ Ω R, ContDiffAt ℝ 1 (E i) x)
    (he : ∀ x ∈ Ω R, Orthonormal ℝ (fun i => E i x))
    (ha : ∀ i j, ContinuousOn (fun x => A x i j) (K r))
    (hb : ∀ i j, ∀ x ∈ K r, ContDiffAt ℝ 1 (fun y => higherRoot (P y) i j) x)
    (hh : ∀ x ∈ K r, ContDiffAt ℝ 1 H x)
    (hw : ∀ k i j, MemLp (fun x => dA x k i j) q (μ r) ∧
        ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω r →
        (∫ x in Ω r, dA x k i j * φ x) = -(∫ x in Ω r, A x i j * D φ x (e k)))
    (hc : ∀ᵐ x ∂(μ r), ∀ m i j, higherCovariant (A x) (dA x) E x (Q (E m x)) i j =
      higherCovariant (A x) (dA x) E x (Q (E i x)) m j)
    (ht : ∀ x ∈ Ω r, let T := higherTensor (P x) (A x) (H x)
      T = !![T 0 0, T 0 1; T 0 1, -T 0 0])
    (hsize : ∀ x ∈ Ω r,
      let B := fun y => higherRoot (P y)
      let V := higherV (higherTensor (P x) (A x) (H x))
      (∀ i j, |B x i j| ≤ M) ∧ (∀ i j, |A x i j| ≤ M * V) ∧
      (∀ m i j, |higherCovariant (B x) (higherPartial B x) E x (Q (E m x)) i j| ≤ M * V) ∧
      (∀ m, |D H x (Q (E m x))| ≤ M * V)) :
    let T := fun x => higherTensor (P x) (A x) (H x)
    ∃ dT : Plane → Fin 2 → Mat,
      (∀ k i j, MemLp (fun x => dT x k i j) q (μ r) ∧
        ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω r →
        (∫ x in Ω r, dT x k i j * φ x) = -(∫ x in Ω r, T x i j * D φ x (e k))) ∧
      ∀ᵐ x ∂(μ r),
        let v := fun m => Q (E m x)
        let w := fun m => higherConnection E x (v m) 0 1
        let a := T x 0 0
        let b := T x 0 1
        let X := higherComponents v (fun k => dT x k 0 0) - (2*b) • w
        let Y := higherComponents v (fun k => dT x k 0 1) + (2*a) • w
        higherSq (higherDefect (P x) X Y) ≤ 2 * (4 * M * (8 * M^3 + M))^2 * higherV (T x)^4 := by
  intro T
  let B := fun x => higherRoot (P x)
  let dT := fun x k => higherTensorDeriv (B x) (A x) (higherPartial B x k) (dA x k) (D H x (e k))
  have hT := higher_weak_tensor (B := B) hp ha hb hh hw
  refine ⟨dT, hT, ?_⟩
  have ht' := higher_weak_entries (T := T) (dT := dT) hp ht hT
  filter_upwards [ae_restrict_mem measurableSet_ball, hc, ht'] with x hx hcx htx
  intro v w a b X Y
  obtain ⟨hb',ha',hd',hh'⟩ := hsize x hx
  have hx' := ball_subset_ball hr.le hx
  have hdE (i) := (hd i x hx').differentiableAt one_ne_zero
  have heE := eventually_of_mem (isOpen_ball.mem_nhds hx') he
  refine higher_codazzi_error hm (one_le_higherV (T x)) hb' ha'
    (fun m => higherCovariant (A x) (dA x) E x (v m))
    (fun m => higherCovariant (B x) (higherPartial B x) E x (v m))
    (fun m => D H x (v m)) X Y hd' hh' hcx ?_
  intro m
  have hprod := higher_covariant_product hdE heE (A x) (B x) (dA x)
    (higherPartial B x) (H x) (D H x) (v m)
  refine hprod.symm.trans ?_
  change higherCovariant (T x) (dT x) E x (v m) = _
  have h₀ : T x = !![a,b;b,-a] := ht x hx
  rw [h₀, show dT x = _ from funext htx]
  exact higher_covariant_entries hdE heE a b (fun k => dT x k 0 0) (fun k => dT x k 0 1) (v m)

end RemovableSingularityLean.OneSidedCurvature
