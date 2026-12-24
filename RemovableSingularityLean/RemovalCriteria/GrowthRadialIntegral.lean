/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVAtlas
public import RemovableSingularityLean.LocalGeometry.SVNewtonField
import RemovableSingularityLean.LocalGeometry.SVWeightedIntegral

/-!
# Integral of the radial divergence on a patch

§3. The compact support of the scalar test localizes
both coordinate components of the radial flux to the open disk.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Metric MeasureTheory LocalGeometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem growth_radial_integral {M : Set E3} {N : E3 → E3} (p : SVPatch M N)
    {u R : Plane → ℝ} (hu : ∀ x ∈ closedBall 0 p.r, ContDiffAt ℝ 1 u x)
    (hk : HasCompactSupport u) (ht : tsupport u ⊆ ball 0 p.r)
    (he : ∀ x ∈ ball 0 p.r, (∑ j, fderiv ℝ (svWeight p.X u
      (fun z => innerSL ℝ (p.X z)) j) x (b j)) = R x) :
    IntegrableOn R (ball 0 p.r) ∧ (∫ x in ball 0 p.r, R x) = 0 := by
  let G := svWeight p.X u (fun z => innerSL ℝ (p.X z))
  refine sv_weighted_divergence (V := 0) (N := 0) (G := G) ?_ ?_ (fun _ _ => contDiffAt_const) ?_
  · intro j i
    exact ⟨fun _ _ => contDiffAt_const, HasCompactSupport.zero, by simp⟩
  · intro j
    have hg : tsupport (G j) ⊆ tsupport u := by
      refine closure_mono fun x hx h => hx ?_
      simp [G, svWeight, h]
    refine ⟨?_, hk.of_isClosed_subset (isClosed_tsupport _) hg, hg.trans ht⟩
    intro x hx
    refine sv_weight_smooth (N := N ∘ p.X) (p.hc x hx) (p.hi x hx)
      (fun i => p.ht x hx (b i)) (hu x hx) ?_ j
    exact (innerSL ℝ (E := E3)).contDiff.contDiffAt.comp x ((p.hc x hx).of_le (by decide))
  · intro x hx
    simpa [G] using he x hx

end RemovableSingularityLean.RemovalCriteria
