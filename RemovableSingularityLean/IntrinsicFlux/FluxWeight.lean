/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCorrected
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Lipschitz regularity of the weighted boundary term

§5. On the closed ray outside the core the two denominators
stay positive. Combine the smooth weight with the Lipschitz test
by restricting the product map to the compact range of the pair.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set
open scoped NNReal ContDiff

theorem flux_weight_lipschitz {l T H : ℝ} {j m f : ℝ → ℝ} {L : ℝ≥0}
    (hl : 0 < l) (hlt : l ≤ T)
    (hj : ∀ t ∈ Icc l T, ContDiffAt ℝ 1 j t) (hm : ∀ t ∈ Icc l T, ContDiffAt ℝ 1 m t)
    (hb : ∀ t ∈ Icc l T, 0 < j t) (hf : LipschitzOnWith L f (Icc l T)) :
    ∃ L' : ℝ≥0, LipschitzOnWith L' (fun t => f t ^ 2 * (j t * fluxCorrected j m l H t))
      (Icc l T) := by
  let W := fun t => j t * fluxCorrected j m l H t
  have hw : ContDiffOn ℝ 1 W (Icc l T) := by
    intro t ht
    have hc : ContDiffAt ℝ 1 (fun t : ℝ => l + t) t := contDiffAt_const.add contDiffAt_id
    have hs : 0 < l + t := add_pos hl (hl.trans_le ht.1)
    have hu : ContDiffAt ℝ 1 (fluxCorrected j m l H) t :=
      (((hm t ht).div (hj t ht) (hb t ht).ne').sub (contDiffAt_const.div hc hs.ne')).add
        (contDiffAt_const.mul hc)
    exact ((hj t ht).mul hu).contDiffWithinAt
  have hk : IsCompact (Icc l T) := by rw [← uIcc_of_le hlt]; exact isCompact_uIcc
  obtain ⟨M, hM⟩ := hw.exists_lipschitzOnWith one_ne_zero (convex_Icc l T) hk
  let G := fun t => (f t, W t)
  have hg : LipschitzOnWith (max L M) G (Icc l T) := hf.prodMk hM
  have hc : ContDiff ℝ 1 (fun z : ℝ × ℝ => z.1 ^ 2 * z.2) :=
    (contDiff_fst.pow 2).mul contDiff_snd
  obtain ⟨A, hA⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hk.image_of_continuousOn hg.continuousOn) hc.locallyLipschitz.locallyLipschitzOn
  exact ⟨_, hA.comp hg (mapsTo_image G _)⟩

end RemovableSingularityLean.IntrinsicFlux
