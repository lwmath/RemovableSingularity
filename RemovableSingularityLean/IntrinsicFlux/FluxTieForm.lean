/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTieTangent
public import RemovableSingularityLean.IntrinsicFlux.FluxFormJump
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.FieldSimp

/-!
# Pairing the two one-form traces at a tie

§5. Reversing the incoming directions reverses the tangent.
The jump estimate for the unit tangent contains the chord length, which
cancels the reciprocal chord length in the interface velocity.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Metric LocalGeometry NormedSpace
open scoped Real RealInnerProductSpace ContDiff

local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ

/-- The one-form evaluated on the oriented interface tangent. -/
@[expose] noncomputable def fluxTieForm (B : Data → Cov) (g : E3 → ℝ) (x b c : E3) : ℝ :=
  fluxOneForm B g x b (fluxTieTangent (gapLocalNormal g x) b c)

theorem flux_tie_form {B : Data → Cov} {M : ℝ} (hb : ContDiff ℝ ∞ B) (hm : 0 < M)
    (hM : ∀ p ∈ fluxFrames, ‖fluxAngularD B p‖ ≤ 2*M)
    {S : Set E3} {g : E3 → ℝ} {x b c : E3} (hs : embedded_surface S)
    (hx : x ∈ S) (hx' : x ∈ closedBall (0 : E3) (1/2)) (hg : defines_surface_at 2 g S x)
    (h₁ : ‖b‖ = 1) (h₂ : ‖c‖ = 1)
    (ht₁ : ⟪gapLocalNormal g x,b⟫ = 0) (ht₂ : ⟪gapLocalNormal g x,c⟫ = 0)
    (hne : b ≠ c) :
    |fluxTieForm B g x b c + fluxTieForm B g x c b| ≤ 2 * (π*M) * gapBaseCurvature S x := by
  let w := fluxTieTangent (gapLocalNormal g x) b c
  have hn := (gap_local_normal_eventually hg).self_of_nhds.2.1
  obtain ⟨ht,hl⟩ := flux_tie_norm hn h₁ h₂ ht₁ ht₂ hne
  change ⟪gapLocalNormal g x,w⟫ = 0 at ht
  change ‖w‖ = 2 / ‖b - c‖ at hl
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hw : ‖normalize w‖ = 1 :=
    norm_normalize_eq_one_iff.mpr (norm_pos_iff.mp ((div_pos zero_lt_two hp).trans_eq hl.symm))
  have htw : ⟪gapLocalNormal g x,normalize w⟫ = 0 := by
    rw [NormedSpace.normalize, real_inner_smul_right, ht, mul_zero]
  have h := flux_form_jump hb hm hM hs hx hx' hg h₁ h₂ hw ht₁ ht₂ htw
  unfold fluxTieForm
  rw [flux_tie_reverse _ b c, map_neg, ← sub_eq_add_neg]
  change |fluxOneForm B g x b w - fluxOneForm B g x c w| ≤ _
  rw [← norm_smul_normalize w, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← mul_sub, abs_mul, abs_of_nonneg (norm_nonneg _)]
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg w)).trans_eq ?_
  rw [hl]
  field_simp

end RemovableSingularityLean.IntrinsicFlux
