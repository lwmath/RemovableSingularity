/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.RSContinuity

/-!
# Local C³ convergence with uniformity in the center

§2. Freeze the position variable, leaving the full normal
variable free off the zero section. The derivatives converge in
multilinear operator norm on compact sets of triples consisting of a
center, a rescaled position and a nonzero normal.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

local notation "P" => E3 × E3
local notation "X" => E3 × P

variable {U : Set E3} {F : P → ℝ}

/-- Local uniform convergence through order three on the joint domain.
The center is a parameter in each of the differentiated functions. -/
theorem rs_local_c3 (hF : ∀ x ∈ U, ∀ z : E3, z ≠ 0 → ContDiffAt ℝ 3 F (x,z)) :
    let A := U ×ˢ {p : P | p.2 ≠ 0}
    TendstoLocallyUniformlyOn (fun t (r : X) => chartScale F r.1 t r.2)
      (fun r => F (r.1,r.2.2)) (𝓝[>] 0) A ∧
    ∀ k : ℕ, k ≤ 3 →
      TendstoLocallyUniformlyOn (fun t (r : X) => iteratedFDeriv ℝ k (chartScale F r.1 t) r.2)
        (fun r => iteratedFDeriv ℝ k (fun p : P => F (r.1,p.2)) r.2) (𝓝[>] 0) A := by
  intro A
  have hc (r : X) (hr : r ∈ A) :
      ContDiffAt ℝ 3 F (r.1 + (0 : ℝ) • r.2.1, r.2.2) := by
    simpa only [zero_smul, add_zero] using hF _ hr.1 _ hr.2
  constructor
  · have h : TendstoLocallyUniformlyOn (fun t (r : X) => chartScale F r.1 t r.2)
        (fun r => chartScale F r.1 0 r.2) (𝓝[>] 0) A := by
      apply rs_local_limit
      intro r hr
      let B := fun u : ℝ × X => (u.2.1 + u.1 • u.2.2.1, u.2.2.2)
      have hB : Continuous B :=
        (continuous_snd.fst.add (continuous_fst.smul continuous_snd.snd.fst)).prodMk
          continuous_snd.snd.snd
      exact (hc r hr).continuousAt.comp (x := (0,r)) (f := B) hB.continuousAt
    simpa only [chartScale_zero] using h
  · intro k hk
    have h : TendstoLocallyUniformlyOn (fun t (r : X) =>
        iteratedFDeriv ℝ k (chartScale F r.1 t) r.2)
        (fun r => iteratedFDeriv ℝ k (chartScale F r.1 0) r.2) (𝓝[>] 0) A := by
      apply rs_local_limit
      intro r hr
      exact rs_continuous_jet (x := fun u : ℝ × X => u.2.1) (t := Prod.fst)
        (p := fun u => u.2.2) continuousAt_snd.fst continuousAt_fst continuousAt_snd.snd
        (hc r hr) hk
    simpa only [chartScale_zero] using h

/-- A common interior scale for all centers and all points in a compact
test set. This ensures that all derivatives used in the limit exist. -/
theorem rs_eventually_c3 (hU : IsOpen U)
    (hF : ∀ x ∈ U, ∀ z : E3, z ≠ 0 → ContDiffAt ℝ 3 F (x,z))
    {C : Set E3} (hC : IsCompact C) (hsub : C ⊆ U)
    {K : Set P} (hK : IsCompact K) (hn : ∀ p ∈ K, p.2 ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ C, ∀ p ∈ K,
      x + t • p.1 ∈ U ∧ ContDiffAt ℝ 3 (chartScale F x t) p := by
  let B := fun u : ℝ × X => u.2.1 + u.1 • u.2.2.1
  have hB : Continuous B := continuous_snd.fst.add (continuous_fst.smul continuous_snd.snd.fst)
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ r ∈ C ×ˢ K, B (t,r) ∈ U := by
    apply (hC.prod hK).eventually_forall_of_forall_eventually
    intro r hr
    exact hB.continuousAt.eventually (hU.eventually_mem
      (show B (0,r) ∈ U by simpa only [B,zero_smul,add_zero] using hsub hr.1))
  apply nhdsWithin_le_nhds
  filter_upwards [he] with t ht x hx p hp
  have hu := ht (x,p) ⟨hx,hp⟩
  exact ⟨hu,contDiffAt_chartScale (hF _ hu _ (hn p hp))⟩

end RemovableSingularityLean.LocalGeometry
