/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteTransport
public import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic.Linarith

/-!
# An inner end meeting the puncture in its closure

§3. Pull a connected component of the spherical section back
along the first coordinate of the radial product. Keeping the foot
fixed and decreasing the radial time gives points on this same end
arbitrarily close to the origin.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Metric Set FiniteGenus

/-- A clopen part of the punctured window accumulating at the origin,
with every point reached from the same component of the inner section. -/
theorem white_inner_end {S : Set E3} {R h : ℝ} (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0})) (h0 : (0 : E3) ∈ closure S)
    (hR : R < 1) (hh : 0 < h) (hhR : 2 * h < R)
    (hz : surface_critical S 0 R (fun y : E3 => ‖y‖ ^ 2 / 2) = ∅)
    (hloc : LocallyConnectedSpace (S ∩ sphere (0 : E3) (h / 2) : Set E3)) :
    let A := S ∩ ball (0 : E3) R
    let L := S ∩ sphere (0 : E3) (h / 2)
    ∃ (x : L) (V : Set A), IsClopen V ∧ (0 : E3) ∈ closure (Subtype.val '' V) ∧
      ∀ z ∈ V, ∃ y ∈ (Subtype.val : L → E3) '' connectedComponent x,
        whiteTravel hs R y z.val := by
  intro A L
  have hR₀ : 0 < R := (mul_pos zero_lt_two hh).trans hhR
  obtain ⟨e, he⟩ := white_radial_product hs hp hR₀ hR hz (half_pos hh)
    (by linarith only [hh, hhR])
  obtain ⟨z, hzS, hzR⟩ := Metric.mem_closure_iff.mp h0 R hR₀
  let z₀ : A := ⟨z, hzS, mem_ball.mpr ((dist_comm _ _).trans_lt hzR)⟩
  let F : A → L := Prod.fst ∘ e.symm
  let x := F z₀
  let V := F ⁻¹' connectedComponent x
  have : LocallyConnectedSpace L := hloc
  have hc : IsClopen V := isClopen_connectedComponent.preimage (continuous_fst.comp e.symm.continuous)
  refine ⟨x, V, hc, Metric.mem_closure_iff.mpr ?_, ?_⟩
  · intro ε hε
    obtain ⟨u, hu, hu'⟩ := exists_between (lt_min (half_pos (sq_pos_of_pos hR₀))
      (half_pos (sq_pos_of_pos hε)))
    let a : Ioo (0 : ℝ) (R ^ 2 / 2) := ⟨u, hu, (lt_min_iff.mp hu').1⟩
    have hv : e (x, a) ∈ V := by
      change (e.symm (e (x, a))).1 ∈ connectedComponent x
      rw [e.symm_apply_apply]
      exact mem_connectedComponent
    refine ⟨(e (x, a)).val, ⟨_, hv, rfl⟩, ?_⟩
    have hq : ‖(e (x, a)).val‖ ^ 2 / 2 = u := (he (x, a)).1
    rw [dist_zero_left, ← sq_lt_sq₀ (norm_nonneg _) hε.le]
    linarith only [hq, (lt_min_iff.mp hu').2]
  · intro w hw
    refine ⟨(F w).val, ⟨F w, hw, rfl⟩, ?_⟩
    have ht := (he (e.symm w)).2
    rw [e.apply_symm_apply] at ht
    exact ht

end RemovableSingularityLean.RemovalCriteria