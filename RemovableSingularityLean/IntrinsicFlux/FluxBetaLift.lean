/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Extending a covector field from the unit normals

Normalize the second argument away from zero. The resulting smooth
field agrees with the prescribed field along every unit normal.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric
open scoped ContDiff

local notation "Cov" => E3 →L[ℝ] ℝ

/-- Evaluate the field at the unit direction of the normal argument. -/
@[expose] noncomputable def fluxBetaLift (β : E3 × E3 → Cov) (z : E3 × E3) : Cov :=
  β (z.1, ‖z.2‖⁻¹ • z.2)

theorem flux_beta_lift {β : E3 × E3 → Cov}
    (hb : ContDiffOn ℝ ∞ β (ball (0 : E3) 1 ×ˢ sphere (0 : E3) 1)) :
    ContDiffOn ℝ ∞ (fluxBetaLift β) (ball (0 : E3) 1 ×ˢ ({0}ᶜ : Set E3)) ∧
      ∀ p : E3 × E3, ‖p.2‖ = 1 → fluxBetaLift β p = β p := by
  let U := ball (0 : E3) 1 ×ˢ ({0}ᶜ : Set E3)
  have hn : ∀ z ∈ U, z.2 ≠ 0 := fun _ hz => hz.2
  have hs : ContDiffOn ℝ ∞ Prod.snd U := contDiff_snd.contDiffOn
  have hi := (hs.norm ℝ hn).inv fun z hz => norm_ne_zero_iff.mpr (hn z hz)
  constructor
  · refine hb.comp (contDiff_fst.contDiffOn.prodMk (hi.smul hs)) ?_
    intro z hz
    refine ⟨hz.1, mem_sphere_zero_iff_norm.mpr ?_⟩
    change ‖‖z.2‖⁻¹ • z.2‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn z hz))]
  · intro p hp
    simp [fluxBetaLift, hp]

end RemovableSingularityLean.IntrinsicFlux
