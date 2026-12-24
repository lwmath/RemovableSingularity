/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabelEndpoints
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Pullback of endpoint derivatives under a change of frame center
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

@[expose] def bandEndpointWithin (S : Set E3) (s : Finset ℝ) (a : ℝ → E3 → ℝ)
    (T : ℝ) (z : E3) : Prop :=
  ∀ c ∈ s, c ≠ 0 →
    let h := bandLabelStop a T c
    DifferentiableWithinAt ℝ (bandClipBias h) S z ∧
      ∀ b ∈ bandOpposite s c, DifferentiableWithinAt ℝ
        (bandClipBias (fun w => min (bandLabelMeet a c b w) (h w))) S z

theorem band_endpoint_pull {r : Finset ℝ} {e : ℝ → ℝ} {q : E3 → E3}
    (hd : bandEndpointWithin S s a T z) (hr : (0 : ℝ) ∈ r) (he : e 0 = 0)
    (hs : ∀ b ∈ r, e b ∈ s) (ho : StrictMonoOn e r)
    (hq : q z = z) (hc : DifferentiableAt ℝ q z) (hm : ∀ᶠ u in 𝓝 z, q u ∈ S) :
    ∀ b ∈ r, b ≠ 0 → bandLabelRegular r (fun c => a (e c) ∘ q) T b z := by
  have hp (f : E3 → ℝ) (hf : DifferentiableWithinAt ℝ f S z) :
      DifferentiableAt ℝ (f ∘ q) z := by
    have hh : DifferentiableWithinAt ℝ f S (q z) := by rwa [hq]
    exact (hh.comp z hc.differentiableWithinAt
      (show MapsTo q (q ⁻¹' S) S from fun _ h => h)).differentiableAt hm
  intro b hb hne
  have hne' := (ho.injOn.ne hb hr hne).trans_eq he
  obtain ⟨hl,hu⟩ := hd _ (hs _ hb) hne'
  refine ⟨hp _ hl,?_⟩
  intro c hc'
  have hb' : e c ∈ bandOpposite s (e b) := by
    unfold bandOpposite at hc' ⊢
    by_cases h : 0 < b
    · have h' := he.symm.trans_lt (ho hr hb h)
      rw [ite_eq_left h,Finset.mem_filter] at hc'
      rw [ite_eq_left h',Finset.mem_filter]
      exact ⟨hs _ hc'.1,(ho hc'.1 hr hc'.2).trans_eq he⟩
    · have h' := (ho.monotoneOn hb hr (le_of_not_gt h)).trans_eq he
      rw [ite_eq_right h,Finset.mem_filter] at hc'
      rw [ite_eq_right h'.not_gt,Finset.mem_filter]
      exact ⟨hs _ hc'.1,he.symm.trans_lt (ho hr hc'.1 hc'.2)⟩
  exact hp _ (hu _ hb')

end RemovableSingularityLean.Weights
