/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVLipBase
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Compact Lipschitz speeds on a surface patch

§2. Pull a test back from the surface image, preserving
relative compact support by injectivity on the closed disk.
Only the forward Lipschitz estimate is required.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A compactly supported Lipschitz test on the surface patch is
admissible for the chart estimates. -/
theorem sv_lipschitz_pullback {X : Plane → E3} {r : ℝ} {φ : E3 → ℝ}
    (hc : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 2 X x)
    (hin : InjOn X (closedBall 0 r))
    (hφ : HasCompactSupport ((X '' ball 0 r).domRestrict φ))
    (hl : ∃ C, LipschitzOnWith C φ (X '' ball 0 r)) :
    HasCompactSupport ((ball 0 r).domRestrict (φ ∘ X)) ∧
      ∃ C, LipschitzOnWith C (φ ∘ X) (ball 0 r) := by
  let s := ball (0 : Plane) r
  let k := closedBall (0 : Plane) r
  have hd : ContDiffOn ℝ 2 X k := fun x hx => (hc x hx).contDiffWithinAt
  have hsk : s ⊆ k := ball_subset_closedBall
  constructor
  · let K := Subtype.val '' tsupport ((X '' s).domRestrict φ)
    have hK : IsCompact K := hφ.isCompact.image continuous_subtype_val
    let L := k ∩ X ⁻¹' K
    have hL : IsCompact L := (isCompact_closedBall _ _).of_isClosed_subset
      (hd.continuousOn.preimage_isClosed_of_isClosed isClosed_closedBall hK.isClosed)
      inter_subset_left
    have hLs : L ⊆ s := by
      rintro x ⟨hx, y, _, he⟩
      obtain ⟨z, hz, hz'⟩ := y.property
      exact (hin (hsk hz) hx (hz'.trans he)) ▸ hz
    have hL' : IsCompact ((Subtype.val : s → Plane) ⁻¹' L) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
      · exact hL
      · exact fun x hx => ⟨⟨x, hLs hx⟩, rfl⟩
    refine HasCompactSupport.of_support_subset_isCompact hL' fun x hx => ?_
    exact ⟨hsk x.property, ⟨X x, mem_image_of_mem X x.property⟩,
      subset_tsupport ((X '' s).domRestrict φ) hx, rfl⟩
  · obtain ⟨C, hC⟩ := hl
    obtain ⟨B, hB⟩ := hd.exists_lipschitzOnWith (by decide)
      (convex_closedBall _ _) (isCompact_closedBall _ _)
    exact ⟨C * B, hC.comp (hB.mono hsk) (mapsTo_image X s)⟩

end RemovableSingularityLean.LocalGeometry
