/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherForm
public import RemovableSingularityLean.OneSidedCurvature.HigherChain
public import RemovableSingularityLean.OneSidedCurvature.HigherMultiplier
import RemovableSingularityLean.LocalGeometry.JOWeakTest
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Testing the angular equation with a real power of V

§4. The derivative of the multiplier is computed from
the same two weak derivatives as the logarithmic gradient. This
avoids any smoothness assumption on the second fundamental form.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric MeasureTheory Set LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Vec" => Fin 2 → ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "B" => ball (0 : Plane)
local notation "K" => closedBall (0 : Plane)
local notation "μ" => fun t : ℝ => volume.restrict (B t)

theorem higher_weighted_angular {r s R : ℝ} {a b : Plane → ℝ}
    {da db : Fin 2 → Plane → ℝ} {θ : Plane → Vec} {g : Plane → ℝ}
    (η : ℝ) (hr : 0 < r) (hrs : r < s) (hsR : s < R)
    (ha : ContinuousOn a (B R)) (hb : ContinuousOn b (B R))
    (hda : ∀ i, MemLp (da i) 4 (μ R)) (hdb : ∀ i, MemLp (db i) 4 (μ R))
    (hwa : ∀ i, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B R →
      (∫ x in B R, da i x * ψ x) = -(∫ x in B R, a x * D ψ x (e i)))
    (hwb : ∀ i, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B R →
      (∫ x in B R, db i x * ψ x) = -(∫ x in B R, b x * D ψ x (e i)))
    (hθ : ∀ i, MemLp (fun x => θ x i) 4 (μ s)) (hg : IntegrableOn g (B s))
    (hd : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B s →
      (∫ x in B s, φ x * g x) =
        -(∫ x in B s, D φ x (e 0) * θ x 1 - D φ x (e 1) * θ x 0))
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ 1 ψ) (hk : HasCompactSupport ψ) (hu : tsupport ψ ⊆ B r) :
    let V := fun x => Real.sqrt (1 + a x ^ 2 + b x ^ 2)
    let Z := fun x => higherLog (a x) (b x) (V x) (fun i => da i x) (fun i => db i x)
    let H := fun x => V x ^ η * (ψ x * g x + η * ψ x * higherWedge (Z x) (θ x) +
      higherWedge (fun i => D ψ x (e i)) (θ x))
    IntegrableOn H (B r) ∧ (∫ x in B r, H x) = 0 := by
  intro V Z H
  let f := fun x => V x ^ η
  let F := fun i x => η * V x ^ (η - 2) * (a x * da i x + b x * db i x)
  let A := fun x => F 0 x * θ x 1 - F 1 x * θ x 0 + f x * g x
  let C := fun x => D ψ x (e 0) * (f x * θ x 1) - D ψ x (e 1) * (f x * θ x 0)
  have hp := higher_weak_power η (hr.trans hrs) hsR ha hb hda hdb hwa hwb
  obtain ⟨hm,hi,he⟩ := weak_form_multiplier (f := f) (F := F)
    (β := fun i x => θ x i) hr hrs (hp.1.mono ball_subset_closedBall)
    (fun i => (hp.2 i).1) (fun i => (hp.2 i).2) hθ hg hd
  have heq : H = fun x => ψ x * A x + C x := by
    funext x
    have hv : 0 < V x := by unfold V; positivity
    unfold H A C F f Z
    simp only [higherWedge, higherLog, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Real.rpow_sub hv, Real.rpow_two, div_eq_mul_inv]
    ring
  have hA : IntegrableOn (fun x => ψ x * A x) (B r) :=
    hi.mul_of_top_right (jo_disk_memLp hψ.continuous.continuousOn ∞)
  have : IsFiniteMeasure (μ r) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hc (i j) : IntegrableOn (fun x => D ψ x (e i) * (f x * θ x j)) (B r) :=
    ((hm j).integrable (by norm_num)).mul_of_top_right
      (jo_disk_memLp (((hψ.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).continuousOn) ∞)
  have hC : IntegrableOn C (B r) := (hc 0 1).sub (hc 1 0)
  rw [heq]
  refine ⟨hA.add hC, ?_⟩
  rw [integral_add hA hC]
  exact eq_neg_iff_add_eq_zero.mp (he ψ hψ hk hu)

end RemovableSingularityLean.OneSidedCurvature
