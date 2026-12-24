/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceChart
public import RemovableSingularityLean.LocalGeometry.LogGapIsolation

/-!
# Relative openness of the base patch

§2. A local chart of the regular patch is an immersion into
the stationary base. Isolation gives an ambient window in which the
entire base belongs to the patch.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology

local notation "Space" => EuclideanSpace ℝ (Fin 3)

/-- The base hypotheses of the comparison give a relatively open patch. -/
theorem isOpen_gap_base {G : Space × Space → ℝ} {B U Ω : Set Space}
    (hB : stationary (fun y v => G (y, v)) B Ω) (hsub : U ⊆ B)
    (hΩ : ∀ p ∈ U, Ω ∈ 𝓝 p) (hU : embedded_surface U) :
    IsOpen ((Subtype.val : B → Space) ⁻¹' U) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro ⟨p, _⟩ hp
  change p ∈ U at hp
  apply preimage_coe_mem_nhds_subtype.mpr
  change U ∈ 𝓝[B] p
  obtain ⟨f, hf⟩ := hU p hp
  obtain ⟨X, s, _, hs, h₀, hx, hX, _, hS, hreg, _, _⟩ := exists_gap_surface_chart hf hp
  subst p
  have hc : ContDiffAt ℝ 1 X 0 := (hX.contDiffAt (hs.mem_nhds h₀)).of_le (by decide)
  obtain ⟨V, hv, h0, _, _, h⟩ := exists_gap_isolation (G := G) hB (hΩ _ hp) hc (hreg 0 h₀)
    ((hs.eventually_mem h₀).mono fun _ hz => hsub (hS hz)) (hs.mem_nhds h₀)
  exact mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hv.mem_nhds h0)))
    (h.trans hS.image_subset)

end RemovableSingularityLean.LocalGeometry
