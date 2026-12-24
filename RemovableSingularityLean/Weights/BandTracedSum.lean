/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabel
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Adding the interior derivatives and traces from all the meetings of a label
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
variable {x : E3} {s : Finset ℝ} {a w : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ T y b : ℝ}

@[expose] def bandTraced (x : E3) (G : E3 → Bias → ℝ) (H : E3 → ℝ) (L : Form) : Prop :=
  let dG := fun u => fderiv ℝ (fun z => G z u) x
  (∀ᵐ u ∂biasMeasure, DifferentiableAt ℝ (fun z => G z u) x) ∧
    Integrable dG biasMeasure ∧
    HasFDerivAt H ((∫ u, dG u ∂biasMeasure) + L) x

theorem band_traced_add {G g : E3 → Bias → ℝ} {H h : E3 → ℝ} {L l : Form}
    (h₀ : bandTraced x G H L) (h₁ : bandTraced x g h l) :
    bandTraced x (fun z u => G z u + g z u) (fun z => H z + h z) (L + l) := by
  let d := fun u => fderiv ℝ (fun z => g z u) x
  let D := fun u => fderiv ℝ (fun z => G z u) x
  have hd : ∀ᵐ u ∂biasMeasure, HasFDerivAt (fun z => G z u + g z u) (D u + d u) x := by
    filter_upwards [h₀.1,h₁.1] with u hu hv
    exact hu.hasFDerivAt.add hv.hasFDerivAt
  have he : (fun u => fderiv ℝ (fun z => G z u + g z u) x) =ᵐ[biasMeasure]
      (fun u => D u + d u) := hd.mono (fun _ h => h.fderiv)
  have hi : Integrable D biasMeasure := h₀.2.1
  have hi' : Integrable d biasMeasure := h₁.2.1
  refine ⟨hd.mono (fun _ h => h.differentiableAt),(hi.add hi').congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add hi hi',add_add_add_comm]
  exact h₀.2.2.add h₁.2.2

theorem band_traced_sum {G : E3 → Bias → ℝ} {H : E3 → ℝ} {L : Form}
    {g : ℝ → E3 → Bias → ℝ} {h : ℝ → E3 → ℝ} {l : ℝ → Form}
    (h₀ : bandTraced x G H L) (hs : ∀ b ∈ s, bandTraced x (g b) (h b) (l b)) :
    bandTraced x (fun z u => G z u + ∑ b ∈ s, g b z u)
      (fun z => H z + ∑ b ∈ s, h b z) (L + ∑ b ∈ s, l b) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,add_zero] using h₀
  | @insert b s hb ih =>
    have hr := ih (fun c hc => hs c (Finset.mem_insert_of_mem hc))
    have ht := band_traced_add hr (hs b (Finset.mem_insert_self _ _))
    simpa only [Finset.sum_insert hb,add_assoc,add_comm,add_left_comm] using ht

end RemovableSingularityLean.Weights
