/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxOrientedFrame
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Tactic.FinCases

/-!
# Lipschitz bounds for the weighted form of a fan

§5. Restrict the test to the compact image of the fan.
The normal and the unweighted covector are locally smooth enough to
give Lipschitz bounds on the compact parameter set.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set OneSidedCurvature
open scoped NNReal ContDiff

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ

private theorem flux_compact_lipschitz {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {I : Set Q} {g : Q → Y} (hI : IsCompact I) (hg : ∀ q ∈ I, ContDiffAt ℝ 1 g q) :
    ∃ L, LipschitzOnWith L g I := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hI
  intro q hq
  obtain ⟨K,V,hV,hK⟩ := (hg q hq).exists_lipschitzOnWith
  exact ⟨K,V,mem_nhdsWithin_of_mem_nhds hV,hK⟩

theorem flux_weighted_form {S : Set E3} {A : Q → E3 × E3} {ν : E3 → E3}
    {f : E3 → ℝ} {B : Data → Cov} {I : Set Q}
    (hI : IsCompact I) (hA : ∀ q ∈ I, ContDiffAt ℝ 1 A q) (hm : ∀ q ∈ I, (A q).1 ∈ S)
    (hν : ∀ q ∈ I, ContDiffAt ℝ 1 (fun z => ν (A z).1) q)
    (hf : LocallyLipschitzOn S f) (hB : ContDiff ℝ ∞ B) :
    let N := fun q => ν (A q).1
    let e := fun q => fluxOrientedFrame (N q) (A q).2
    let H := fun q => B (((A q).1,N q),e q)
    (∀ q ∈ I, ContDiffAt ℝ 1 H q) ∧ ∃ L, LipschitzOnWith L (fun q => f (A q).1 ^ 2 • H q) I ∧
      LipschitzOnWith L N I := by
  intro N e H
  have hh (q) (hq : q ∈ I) : ContDiffAt ℝ 1 H q := by
    have he (i) : ContDiffAt ℝ 1 (fun z => e z i) q := by
      fin_cases i
      · exact (hA q hq).snd
      exact (tubeCrossL.contDiff.contDiffAt.comp q (hν q hq)).clm_apply (hA q hq).snd
    have hc : ContDiffAt ℝ 1 (fun z => (((A z).1,N z),e z)) q :=
      ((hA q hq).fst.prodMk (hν q hq)).prodMk (contDiffAt_pi.mpr he)
    exact (hB.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt.comp q hc
  refine ⟨hh, ?_⟩
  let X := fun q => (A q).1
  obtain ⟨K,hX⟩ := flux_compact_lipschitz (g := X) hI (fun q hq => (hA q hq).fst)
  obtain ⟨M,hM⟩ := flux_compact_lipschitz hI hh
  obtain ⟨R,hR⟩ := flux_compact_lipschitz hI hν
  have hs : X '' I ⊆ S := image_subset_iff.mpr fun q hq => hm q hq
  obtain ⟨F,hF⟩ := (hf.mono hs).exists_lipschitzOnWith_of_compact
    (hI.image_of_continuousOn hX.continuousOn)
  let G := fun q => (f (X q),H q)
  have hg : LipschitzOnWith (max (F * K) M) G I := (hF.comp hX (mapsTo_image X _)).prodMk hM
  have hw : ContDiff ℝ 1 (fun z : ℝ × Cov => z.1 ^ 2 • z.2) :=
    (contDiff_fst.pow 2).smul contDiff_snd
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hI.image_of_continuousOn hg.continuousOn) hw.locallyLipschitz.locallyLipschitzOn
  exact ⟨_, (hL.comp hg (mapsTo_image G _)).weaken (le_max_left _ R),
    hR.weaken (le_max_right _ R)⟩

end RemovableSingularityLean.IntrinsicFlux
