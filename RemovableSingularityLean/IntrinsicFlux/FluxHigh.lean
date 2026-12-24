/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Curvature control near a contact center

At an active reciprocal-curvature constraint the cap forces the
curvature above four. The Lipschitz bound for the radius then gives
curvature control on the intrinsic ball needed for the core estimate.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature

theorem flux_high {S : Set E3} {p : E3} {d : ℝ} (hs : embedded_surface S)
    (hd : 0 < d) (hd' : d ≤ 1 / 8) (hp : p ∈ S)
    (he : cappedRadius S d p * (1 + gapBaseCurvature S p) = 1) :
    let Q := gapBaseCurvature S p
    4 < Q ∧ 1 / (8 * Q) ≤ cappedRadius S d p ∧ (∀ x ∈ S,
      intrinsicEDist S p x ≤ ENNReal.ofReal (1 / (8 * Q)) → gapBaseCurvature S x ≤ 2 * Q) := by
  intro Q
  change cappedRadius S d p * (1 + Q) = 1 at he
  have hr := cappedRadius_pos hs hd hp
  have hcap := (cappedRadius_le_cap hd.le S p).trans hd'
  have hn : 0 ≤ 1 + Q := (pos_of_mul_pos_right (zero_lt_one.trans_eq he.symm) hr.le).le
  have hQ : 4 < Q := by linarith only [he, mul_le_mul_of_nonneg_right hcap hn]
  have hq : 0 < Q := by linarith only [hQ]
  have hb : 1 / (8 * Q) ≤ cappedRadius S d p / 4 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [he, hcap])
  refine ⟨hQ, by linarith only [hb, hr], ?_⟩
  intro x hx hdist
  have hl : 1 / (2 * Q) ≤ 3 * cappedRadius S d p / 4 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [he, hcap])
  have h := flux_radius_step S d (by positivity) hdist
  have hu : 1 / (2 * Q) ≤ 1 / (1 + gapBaseCurvature S x) :=
    le_trans (by linarith only [hl, hb, h]) (cappedRadius_le_reciprocal hx d)
  have hx' := one_div_pos.mp ((show 0 < 1 / (2 * Q) by positivity).trans_le hu)
  exact (le_add_of_nonneg_left zero_le_one).trans
    ((one_div_le_one_div (by positivity : 0 < 2 * Q) hx').mp hu)

end RemovableSingularityLean.IntrinsicFlux
