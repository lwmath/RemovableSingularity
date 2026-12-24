/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandTerminalSpeed
public import RemovableSingularityLean.Weights.BandTerminalTrace

/-!
# Moving endpoint term at the final length

§6. Use one term for each terminal atom. Contract the
one-sided difference with the differential of the moving bias
before bounding its absolute value.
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

@[expose] noncomputable def bandTerminalTerm (P : Bilin) (Y : ℝ → E3)
    (a : ℝ → E3 → ℝ) (x : E3) (s : Finset ℝ) (m k : ℝ → ℝ) (θ T y : ℝ) : ℝ :=
  let v := (if 0 < y then 1 else -1 : ℝ) • (terminalDrop s m k θ T 0 y • Y y)
  (-2) * P v (bandRaise x (fderiv ℝ (bandTerminalBias a T y) x))

theorem band_terminal_term (hf : bandFrame S M δ i x p n s a)
    (hm : ∀ z ∈ s, 0 < m z) (hk : Continuous k) (hi : Integrable k)
    (θ : ℝ) (Y : ℝ → E3) (P : Bilin) (hy : y ∈ terminalAtoms s 0 T)
    {u : Bias} (hu : entryTime 0 y u = T) :
    let V := fun u => entryDrop s m k θ T 0 y u • Y y
    let du := bandRaise x (fderiv ℝ (bandTerminalBias a T y) x)
    bandTerminalBias a T y x = (u : ℝ) ∧
      ∃ l r : E3, Tendsto V (𝓝[<] u) (𝓝 l) ∧ Tendsto V (𝓝[>] u) (𝓝 r) ∧
        -2 * P (l-r) du = bandTerminalTerm P Y a x s m k θ T y := by
  intro V du
  obtain ⟨l,r,hl,hr,he⟩ := band_terminal_trace hm hf.2.2.2.2.2.2.2.1 hk hi θ Y hy hu
  refine ⟨band_terminal_bias_eq hf hy hu,l,r,hl,hr,?_⟩
  rw [he]
  rfl

end RemovableSingularityLean.Weights
