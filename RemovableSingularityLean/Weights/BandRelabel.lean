/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabelEndpoints
import Mathlib.Order.Filter.Finite

/-!
# Changing the center of the finite list of surface hits

Retain every hit at the cutoff. Labels strictly outside the
cutoff stay outside on a common neighborhood.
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

theorem band_relabel (h0 : (0 : ℝ) ∈ s) (hT : 0 < T)
    (hz : a 0 z = 0) (ho : StrictMonoOn (fun c => a c z) s)
    (hc : ∀ c ∈ s, ContinuousAt (a c) z) :
    ∃ (r : Finset ℝ) (e : ℝ → ℝ), 0 ∈ r ∧ e 0 = 0 ∧
      (∀ b ∈ r, e b ∈ s ∧ a (e b) z = b) ∧ StrictMonoOn e r ∧ (∀ b ∈ r, |b| ≤ T) ∧
      ∀ᶠ w in 𝓝 z, ∀ t : ℝ, |t| ≤ T →
        (t ∈ s.image (fun c => a c w) ↔ t ∈ r.image (fun b => a (e b) w)) := by
  let f := fun c => a c z
  let r := (s.image f).filter fun b => |b| ≤ T
  let e := Function.invFunOn f (s : Set ℝ)
  have he (b) (hb : b ∈ r) : e b ∈ s ∧ f (e b) = b :=
    Function.invFunOn_pos (Finset.mem_image.mp (Finset.mem_filter.mp hb).1)
  have hinv (c) (hc : c ∈ s) : e (f c) = c := ho.injOn.leftInvOn_invFunOn hc
  have he0 : e 0 = 0 := (congrArg e hz.symm).trans (hinv 0 h0)
  have hr : (0 : ℝ) ∈ r := Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨0,h0,hz⟩,by rw [abs_zero]; exact hT.le⟩
  refine ⟨r,e,hr,he0,he,?_,fun _ h => (Finset.mem_filter.mp h).2,?_⟩
  · intro b hb c hc' hbc
    apply (ho.lt_iff_lt (he b hb).1 (he c hc').1).mp
    exact (he b hb).2.trans_lt (hbc.trans_eq (he c hc').2.symm)
  have hs : ∀ᶠ w in 𝓝 z, ∀ c ∈ s, |a c w| ≤ T → |f c| ≤ T := by
    refine (Finset.eventually_all _).mpr fun c hb => ?_
    by_cases h : |f c| ≤ T
    · exact Eventually.of_forall fun _ _ => h
    exact ((hc c hb).abs.eventually (lt_mem_nhds (lt_of_not_ge h))).mono
      fun _ hh h' => (hh.not_ge h').elim
  filter_upwards [hs] with w hw
  intro t ht
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨c,hc',rfl⟩
    exact ⟨f c,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hc',hw c hc' ht⟩,
      by rw [hinv c hc']⟩
  · rintro ⟨b,hb,rfl⟩
    exact ⟨e b,(he b hb).1,rfl⟩

end RemovableSingularityLean.Weights
