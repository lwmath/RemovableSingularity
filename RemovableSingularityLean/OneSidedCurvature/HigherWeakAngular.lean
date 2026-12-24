/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherAngularLift
public import RemovableSingularityLean.OneSidedCurvature.HigherNumerator
import RemovableSingularityLean.OneSidedCurvature.HigherMultiplier
import RemovableSingularityLean.OneSidedCurvature.HigherChain
import Mathlib.Tactic.Positivity

/-!
# Weak exterior derivative of the angular one-form

§4. Use the same weak partials in the numerator and in
the inverse square. This computes dθ on the chart without taking
second derivatives of either centered entry.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric MeasureTheory Set
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Vec" => Fin 2 → ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "B" => ball (0 : Plane)
local notation "μ" => fun t : ℝ => volume.restrict (B t)

@[expose] noncomputable def higherSpin (E : Fin 2 → Plane → E3) (x : Plane) : Vec :=
  fun i => ⟪D (E 0) x (e i), E 1 x⟫

@[expose] noncomputable def higherSpinDensity (E : Fin 2 → Plane → E3) (x : Plane) : ℝ :=
  ⟪D (E 0) x (e 1), D (E 1) x (e 0)⟫ - ⟪D (E 0) x (e 0), D (E 1) x (e 1)⟫

theorem higher_weak_angular {r R : ℝ} {a b : Plane → ℝ} {da db : Fin 2 → Plane → ℝ}
    {E : Fin 2 → Plane → E3} (hr : 0 < r) (hrR : r < R)
    (ha : ContinuousOn a (B R)) (hb : ContinuousOn b (B R))
    (hda : ∀ i, MemLp (da i) 4 (μ R)) (hdb : ∀ i, MemLp (db i) 4 (μ R))
    (hwa : ∀ i, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B R →
      (∫ x in B R, da i x * ψ x) = -(∫ x in B R, a x * D ψ x (e i)))
    (hwb : ∀ i, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B R →
      (∫ x in B R, db i x * ψ x) = -(∫ x in B R, b x * D ψ x (e i)))
    (hE : ∀ i, ∀ x ∈ B R, ContDiffAt ℝ 1 (E i) x) :
    let V := fun x => Real.sqrt (1 + a x ^ 2 + b x ^ 2)
    let X := fun x => (fun i => da i x) - (2*b x) • higherSpin E x
    let Y := fun x => (fun i => db i x) + (2*a x) • higherSpin E x
    let θ := fun x => higherAngular (a x) (b x) (V x) (X x) (Y x)
    let dθ := fun x => higherAngularDensity (a x) (b x) (V x) (X x) (Y x) (higherSpinDensity E x)
    (∀ i, MemLp (fun x => θ x i) 4 (μ r)) ∧ IntegrableOn dθ (B r) ∧
      ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B r →
        (∫ x in B r, ψ x * dθ x) =
          -(∫ x in B r, D ψ x (e 0) * θ x 1 - D ψ x (e 1) * θ x 0) := by
  intro V X Y θ dθ
  obtain ⟨s,hrs,hsR⟩ := exists_between hrR
  let w := higherSpin E
  let k := higherSpinDensity E
  let Z := fun i x => a x * da i x + b x * db i x
  let N := fun i x => a x * db i x - b x * da i x + 2 * (a x ^ 2 + b x ^ 2) * w x i
  let dN := fun x => 2 * (da 0 x * db 1 x - da 1 x * db 0 x) +
    4 * (Z 0 x * w x 1 - Z 1 x * w x 0) + 2 * (a x ^ 2 + b x ^ 2) * k x
  let f := fun x => V x ^ (-2 : ℝ)
  let F := fun i x => (-2 : ℝ) * V x ^ ((-2 : ℝ) - 2) * Z i x
  have hp := higher_weak_power (-2) (hr.trans hrs) hsR ha hb hda hdb hwa hwb
  obtain ⟨hN,hg,hβ⟩ := higher_weak_numerator (hr.trans hrs) hsR ha hb hda hdb hwa hwb hE
  have hv (x) : 0 < V x := by unfold V; positivity
  have hθ : θ = fun x i => f x * N i x := by
    funext x i
    have hc := (higher_log_covariant (a x) (b x) (V x)
      (fun j => da j x) (fun j => db j x) (w x)).2
    have hf : f x = (V x ^ 2)⁻¹ := by simp [f]
    rw [hf]
    exact congrFun hc i
  have hd : dθ = fun x => F 0 x * N 1 x - F 1 x * N 0 x + f x * dN x := by
    funext x
    exact (higher_density_product (a := a x) (b := b x)
      (show V x ^ 2 = _ from Real.sq_sqrt (by positivity)) (hv x)
      (fun j => da j x) (fun j => db j x) (w x) (k x)).symm
  rw [hθ,hd]
  exact weak_form_multiplier (f := f) (F := F) (β := N) (g := dN) hr hrs
    (hp.1.mono ball_subset_closedBall) (fun i => (hp.2 i).1) (fun i => (hp.2 i).2) hN hg hβ

end RemovableSingularityLean.OneSidedCurvature
