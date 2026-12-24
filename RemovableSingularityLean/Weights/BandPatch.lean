/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabelEndpoints
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Order.OrderClosed

/-!
# A fixed list of hits in a surface neighborhood

Moving the base point can remove labels from the counting
segment. Their continuations on the surface remain available.
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

@[expose] def bandPatch (S : Set E3) (T : ℝ) (z : E3) (n : E3 → E3)
    (s : Finset ℝ) (a : ℝ → E3 → ℝ) : Prop :=
  ContDiffAt ℝ 1 n z ∧ (0 : ℝ) ∈ s ∧ StrictMonoOn (fun c => a c z) s ∧
  (∀ c ∈ s, ContDiffAt ℝ 1 (a c) z) ∧
  ∀ᶠ u in 𝓝[S] z, (gapBaseNormal S u u = n u ∨ gapBaseNormal S u u = -n u) ∧
    a 0 u = 0 ∧ (∀ c ∈ s, bandPoint u (n u) (a c u) ∈ S) ∧
    ∀ t, t ∈ bandAtoms S u (n u) T ↔ t ∈ s.image (fun c => a c u) ∧ |t| ≤ T

theorem band_patch (hf : bandFrame S M δ i x p n s a) :
    ∀ᶠ z in 𝓝[S] x, bandPatch S (bandLength (δ (i+1)*M)) z n s a := by
  obtain ⟨_,_,_,hp,_,hn,hs,h0,_,ha,hz,hc,hcov⟩ := hf
  have ho : ∀ᶠ z in 𝓝 x, StrictMonoOn (fun c => a c z) s := by
    have hh : ∀ᶠ z in 𝓝 x, ∀ b ∈ s, ∀ c ∈ s, b < c → a b z < a c z := by
      refine (Finset.eventually_all _).mpr fun b hb => (Finset.eventually_all _).mpr fun c hd => ?_
      by_cases h : b < c
      · have he : a b x < a c x := by rwa [ha b hb,ha c hd]
        exact ((hc b hb).1.continuousAt.eventually_lt (hc c hd).1.continuousAt he).mono
          fun _ h' _ => h'
      exact Eventually.of_forall fun _ h' => (h h').elim
    exact hh.mono fun _ h _ hb _ hd => h _ hb _ hd
  have hd : ∀ᶠ z in 𝓝 x, ∀ c ∈ s, ContDiffAt ℝ 1 (a c) z :=
    (Finset.eventually_all _).mpr fun c h => (hc c h).1.eventually (by simp)
  have he : ∀ᶠ z in 𝓝 x, ∀ c ∈ s, bandHit p n a c z ∈ S :=
    (Finset.eventually_all _).mpr fun c h => (hc c h).2.2.1
  have hv : ∀ᶠ u in 𝓝[S] x, (gapBaseNormal S u u = n u ∨ gapBaseNormal S u u = -n u) ∧
      a 0 u = 0 ∧ (∀ c ∈ s, bandPoint u (n u) (a c u) ∈ S) ∧
      ∀ t, t ∈ bandAtoms S u (n u) (bandLength (δ (i+1)*M)) ↔
        t ∈ s.image (fun c => a c u) ∧ |t| ≤ bandLength (δ (i+1)*M) := by
    filter_upwards [hp,nhdsWithin_le_nhds hs,nhdsWithin_le_nhds hz,
      nhdsWithin_le_nhds he,nhdsWithin_le_nhds hcov] with u hu h₁ h₂ h₃ h₄
    unfold bandHit at h₃
    rw [hu] at h₁ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  filter_upwards [nhdsWithin_le_nhds (hn.eventually (by simp)),nhdsWithin_le_nhds ho,
    nhdsWithin_le_nhds hd,eventually_eventually_nhdsWithin.mpr hv] with z h₁ h₂ h₃ h₄
  exact ⟨h₁,h0,h₂,h₃,h₄⟩

end RemovableSingularityLean.Weights
