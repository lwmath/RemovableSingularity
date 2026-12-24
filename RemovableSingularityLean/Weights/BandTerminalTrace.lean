/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFrame
public import RemovableSingularityLean.OrderedLine.PerturbTerminal

/-!
# One-sided velocity contributions at the terminal length

§6. A positive entry is active on the left of the terminal
bias. A negative entry is active on the right. Both contributions
are retained if the two entries reach the cutoff together.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {s : Finset ℝ} {m k : ℝ → ℝ} {L J θ T d A D : ℝ}
variable {P : Bilin} {Y : ℝ → E3} {y : ℝ} {C : ℝ}
variable {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3}
  {p n : E3 → E3} {a : ℝ → E3 → ℝ} {W : E3 → ℝ}

theorem band_terminal_trace (hm : ∀ z ∈ s, 0 < m z) (h0 : (0:ℝ) ∈ s)
    (hk : Continuous k) (hi : Integrable k) (θ : ℝ) (Y : ℝ → E3)
    (hy : y ∈ terminalAtoms s 0 T) {u : Bias} (hu : entryTime 0 y u = T) :
    let V := fun u => entryDrop s m k θ T 0 y u • Y y
    ∃ l r : E3, Tendsto V (𝓝[<] u) (𝓝 l) ∧ Tendsto V (𝓝[>] u) (𝓝 r) ∧
      l - r = (if 0 < y then 1 else -1 : ℝ) • (terminalDrop s m k θ T 0 y • Y y) := by
  intro V
  obtain ⟨hy',hne,_⟩ := mem_terminalAtoms.mp hy
  rcases hne.lt_or_gt with hn|hp
  · obtain ⟨hl,hr⟩ := tendsto_entryDrop_terminal_left hm h0 hk hi hy' hn θ hu
    refine ⟨_,_,hl.smul tendsto_const_nhds,hr.smul tendsto_const_nhds,?_⟩
    rw [zero_smul,zero_sub,ite_eq_right hn.not_gt,neg_one_smul]
  obtain ⟨hl,hr⟩ := tendsto_entryDrop_terminal_right hm h0 hk hi hy' hp θ hu
  refine ⟨_,_,hl.smul tendsto_const_nhds,hr.smul tendsto_const_nhds,?_⟩
  rw [zero_smul,sub_zero,ite_eq_left hp,one_smul]

end RemovableSingularityLean.Weights
