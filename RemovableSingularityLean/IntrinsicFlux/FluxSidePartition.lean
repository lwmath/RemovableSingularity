/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxDoubleJump
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Both sides of every arc piece

§5. At every parameter, the two selected
labels exhaust the terminal fiber. Write the arclength density
intrinsically so that it does not depend on either label.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

open MeasureTheory Function

theorem flux_side_partition {S Z : Set E3} {s : E3 → ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} {γ : ℝ → E3} {I : Set ℝ} (f : E3 → ℝ)
    (htr : FluxArcTransfer S Z s A T) (hI : MeasurableSet I) (hn : I.Nonempty)
    (hγ : InjOn γ I) (hg : ∀ t ∈ I, DifferentiableAt ℝ γ t ∧ deriv γ t ≠ 0 ∧
      DifferentiableAt ℝ (s ∘ γ) t ∧ ∀ᶠ u in 𝓝 t, γ u ∈ S) :
    let Y := fluxEndpoint A T
    let J := Z ×ˢ Ioc (-π) π
    let W := fun p θ => fluxScalarWeight f (fun q => (A p q).1) (T p θ,θ)
    (∀ t ∈ I,
      let F := {q ∈ J | (Y q).1 = γ t}
      BijOn (fun q => (Y q).2) F (fluxIncoming S s (γ t)) ∧
      ∃ q r, q ≠ r ∧ F = {q,r}) →
    ∃ (B : ℕ → Set ℝ) (p : ℕ → Bool → E3) (a : ℕ → Bool → ℝ → ℝ),
      (⋃ n, B n) = I ∧ Pairwise (Disjoint on B) ∧
      ∀ n, MeasurableSet (B n) ∧
        (∀ b, p n b ∈ Z ∧ ContinuousOn (a n b) (B n)) ∧
        (∀ t ∈ B n, ∀ b, a n b t ∈ Ioc (-π) π ∧ (Y (p n b,a n b t)).1 = γ t) ∧
        (∀ t ∈ B n, Injective fun b => (p n b,a n b t)) ∧
        (∀ t ∈ B n, ∀ q ∈ J, (Y q).1 = γ t → ∃ b, (p n b,a n b t) = q) ∧
        (∫⁻ θ in a n true '' B n, W (p n true) θ) +
          (∫⁻ θ in a n false '' B n, W (p n false) θ) =
        ∫⁻ t in B n, fluxWeightedDensity S s f γ t := by
  intro Y J W h
  obtain ⟨B,p,p',a,b,he,hd,hB⟩ := htr hI hn hγ hg (fun t ht => by
    obtain ⟨q,r,hne,he⟩ := (h t ht).2
    have hq : q ∈ {q ∈ J | (Y q).1 = γ t} := by rw [he]; simp
    have hr : r ∈ {q ∈ J | (Y q).1 = γ t} := by rw [he]; simp
    exact ⟨q,hq.1,r,hr.1,hne,hq.2,hr.2⟩)
  refine ⟨B,fun n i => if i then p n else p' n,fun n i => if i then a n else b n,he,hd,?_⟩
  intro n
  obtain ⟨hp,hp',hm,ha,hb,hl,hint⟩ := hB n
  have hj := fun t (ht : t ∈ B n) => by
    have hi : t ∈ I := he ▸ mem_iUnion.mpr ⟨n,ht⟩
    exact flux_double_jump (h t hi).1 (h t hi).2 (hl t ht).1 (hl t ht).2.1
      (hl t ht).2.2.1 (hl t ht).2.2.2.1 (hl t ht).2.2.2.2
  refine ⟨hm,?_,?_,?_,?_,(hint f).trans ?_⟩
  · rintro (_|_)
    · exact ⟨hp',hb⟩
    · exact ⟨hp,ha⟩
  · rintro t ht (_|_)
    · exact ⟨(hl t ht).2.1.2,(hl t ht).2.2.2.2⟩
    · exact ⟨(hl t ht).1.2,(hl t ht).2.2.2.1⟩
  · intro t ht i j hij
    cases i <;> cases j
    · rfl
    · exact ((hl t ht).2.2.1 hij.symm).elim
    · exact ((hl t ht).2.2.1 hij).elim
    · rfl
  · intro t ht q hq hq'
    have hmem : q ∈ {q ∈ J | (Y q).1 = γ t} := ⟨hq,hq'⟩
    rw [(hj t ht).1,mem_insert_iff,mem_singleton_iff] at hmem
    exact hmem.elim (fun h => ⟨true,h.symm⟩) (fun h => ⟨false,h.symm⟩)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hm] with t ht
  unfold fluxWeightedDensity
  rw [(hj t ht).2]

end RemovableSingularityLean.IntrinsicFlux
