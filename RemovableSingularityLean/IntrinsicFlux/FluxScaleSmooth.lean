/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxApproximation
import RemovableSingularityLean.LocalGeometry.ChartScale
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Rescaling smooth covectors about an arbitrary center

Translation and contraction act only on the position variable, so
they commute with frame rotation. The linear part has operator norm
at most one for the product norm, also at scale zero.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open LocalGeometry
open scoped ContDiff

local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

/-- Translate and rescale the position, keeping the normal fixed. -/
@[expose] noncomputable def fluxScalePoint (c : E3) (r : ℝ) (p : E3 × E3) : E3 × E3 :=
  (c + r • p.1,p.2)

/-- The position rescaling on frame data leaves both frame vectors unchanged. -/
@[expose] noncomputable def fluxScaleFrame (c : E3) (r : ℝ) (p : Data) : Data :=
  (fluxScalePoint c r p.1,p.2)

private theorem flux_scale_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → Cov} (hF : ContDiff ℝ ∞ F) (R : X → X) (a : X) (L : X →L[ℝ] X)
    (hL : ‖L‖ ≤ 1) (he : ∀ p, R p = a + L p) :
    ContDiff ℝ ∞ (F ∘ R) ∧ ∀ p, ‖D (F ∘ R) p‖ ≤ ‖D F (R p)‖ := by
  rw [funext he]
  refine ⟨hF.comp (contDiff_const.add L.contDiff),?_⟩
  intro p
  have hd : HasFDerivAt (fun x => a + L x) L p := L.hasFDerivAt.const_add a
  rw [fderiv_comp _ (hF.differentiable (by simp) _) hd.differentiableAt,hd.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hL)

theorem flux_scale_smooth {B : Data → Cov} {β : E3 × E3 → Cov}
    (hB : ContDiff ℝ ∞ B) (hβ : ContDiff ℝ ∞ β) (c : E3) {r : ℝ} (hr : |r| ≤ 1) :
    ContDiff ℝ ∞ (B ∘ fluxScaleFrame c r) ∧ ContDiff ℝ ∞ (β ∘ fluxScalePoint c r) ∧
    (∀ p, fluxAngularD (B ∘ fluxScaleFrame c r) p = fluxAngularD B (fluxScaleFrame c r p) ∧
      ‖D (B ∘ fluxScaleFrame c r) p‖ ≤ ‖D B (fluxScaleFrame c r p)‖) ∧
    (∀ p, ‖D (β ∘ fluxScalePoint c r) p‖ ≤ ‖D β (fluxScalePoint c r p)‖) := by
  have hp (v : E3 × E3) : ‖chartScaleLinear r v‖ ≤ ‖v‖ := by
    rw [chartScaleLinear_apply,Prod.norm_def,Prod.norm_def,norm_smul,Real.norm_eq_abs]
    exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) hr) le_rfl
  have hL : ‖chartScaleLinear r‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact hp v
  let M : Data →L[ℝ] Data := (chartScaleLinear r).prodMap (ContinuousLinearMap.id ℝ _)
  have hM : ‖M‖ ≤ 1 := by
    refine M.opNorm_le_bound zero_le_one fun v => ?_
    rw [one_mul,Prod.norm_def,Prod.norm_def]
    exact max_le_max (hp v.1) le_rfl
  have he (p) : fluxScalePoint c r p = (c,0) + chartScaleLinear r p := by
    simp only [fluxScalePoint,chartScaleLinear_apply,Prod.mk_add_mk,zero_add]
  have he' (p) : fluxScaleFrame c r p = ((c,0),0) + M p := by
    change (fluxScalePoint c r p.1,p.2) = ((c,0),0) + (chartScaleLinear r p.1,p.2)
    simp only [he,Prod.mk_add_mk,zero_add]
  obtain ⟨hb,hb'⟩ := flux_scale_comp hB _ _ _ hM he'
  obtain ⟨ha,ha'⟩ := flux_scale_comp hβ _ _ _ hL he
  exact ⟨hb,ha,fun p => ⟨rfl,hb' p⟩,ha'⟩

end RemovableSingularityLean.IntrinsicFlux
