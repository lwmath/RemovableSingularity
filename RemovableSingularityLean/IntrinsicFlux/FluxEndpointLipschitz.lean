/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowFamily
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Lipschitz parametrization of the terminal curve

§5. Restrict the flow to the compact
graph of the stopping time, which stays inside the open strip.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set OneSidedCurvature
open scoped Real NNReal

local notation "Q" => ℝ × ℝ

theorem flux_endpoint_lipschitz {S : Set E3} {d : ℝ} {A : Q → E3 × E3} {T : ℝ → ℝ}
    (hA : MassFlowOn S A (Ioo 0 (2*d))) (ht : ∀ θ ∈ Icc (-π) π, T θ ∈ Ioo 0 (2*d))
    {L : ℝ≥0} (hL : LipschitzOnWith L T (Icc (-π) π)) :
    ∃ M, LipschitzOnWith M (fun θ => (A (T θ,θ)).1) (Icc (-π) π) := by
  let z := fun θ => (T θ,θ)
  let X := fun q => (A q).1
  have hz : LipschitzOnWith (max L 1) z (Icc (-π) π) :=
    hL.prodMk (LipschitzWith.id.lipschitzOnWith)
  have hc := isCompact_Icc.image_of_continuousOn hz.continuousOn
  have hX : LocallyLipschitzOn (z '' Icc (-π) π) X := by
    rintro _ ⟨θ,hθ,rfl⟩
    obtain ⟨K,V,hV,hK⟩ := (hA _ (ht θ hθ) θ).2.fst.exists_lipschitzOnWith
    exact ⟨K,V,mem_nhdsWithin_of_mem_nhds hV,hK⟩
  obtain ⟨K,hK⟩ := hX.exists_lipschitzOnWith_of_compact hc
  exact ⟨_,hK.comp hz (mapsTo_image _ _)⟩

end RemovableSingularityLean.IntrinsicFlux
