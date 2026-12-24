/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandTerminalSupport
public import RemovableSingularityLean.OrderedLine.PerturbTerminal

/-!
# Terminal drops on the moving frame

§6. The mass strictly before the cutoff already
places the cumulative kernel below its support outside the exceptional
set. This holds both before and after adding a single terminal atom.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real OrderedLine MeasureTheory

variable {S : Set E3} {p n : E3 → E3} {x : E3} {W : E3 → ℝ}
  {s : Finset ℝ} {a : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ J M : ℝ}
  {δ : ℕ → ℝ} {i : ℕ}

theorem band_terminal_atom (hf : bandFrame S M δ i x p n s a)
    (hs : Function.support k ⊆ Icc (-1) 1) (hJ : 0 < J)
    (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (he : x ∉ bandExceptional S W θ (δ (i+1)*M) J) :
    let L := δ (i+1)*M
    let T := bandLength L
    let g := scaledKernel k L J
    let m := fun y => bandMass W (p x) (n x) (a y x)
    ∀ y ∈ terminalAtoms s 0 T, terminalDrop s m g θ T 0 y = 0 := by
  intro L T g m y hy
  obtain ⟨hy',hne,u,hu⟩ := mem_terminalAtoms.mp hy
  have ht := (band_terminal_support hf hs hJ hw he).2 u
  obtain ⟨_,_,_,_,_,_,_,_,_,ha,_,hc,_⟩ := hf
  have hm : 0 < m y := hw _ (hc y hy').2.2.2
  have hp : terminalMass s m 0 T y = ∑ z ∈ s with entryTime 0 (a z x) u < T, m z := by
    rw [← entryMass_terminal s m hne hu, entryMass, preceding, hu, add_zero]
    congr 1
    ext z
    simp only [Finset.mem_filter]
    exact and_congr_right fun hz => by rw [ha z hz]
  have hz (q : ℝ) (hq : 0 ≤ q) :
      cumulative g (-log ((terminalMass s m 0 T y + q) * T ^ θ)) = 0 := by
    rw [hp]
    exact (ht q hq).2.1
  have h₀ := hz 0 le_rfl
  rw [add_zero] at h₀
  rw [terminalDrop, massDrop, h₀, hz _ hm.le, sub_zero]

theorem band_terminal_nonneg {m : ℝ → ℝ} {T y : ℝ}
    (hm : ∀ z ∈ s, 0 < m z) (hx : (0 : ℝ) ∈ s)
    (hk : Continuous k) (hi : Integrable k) (hn : ∀ v, 0 ≤ k v) (θ : ℝ)
    (hy : y ∈ terminalAtoms s 0 T) : 0 ≤ terminalDrop s m k θ T 0 y := by
  obtain ⟨hy',hne,u,hu⟩ := mem_terminalAtoms.mp hy
  have he := integral_entryDensity_eq_massDrop hm hx hy' hne hk hi θ u
  rw [hu, entryMass_terminal s m hne hu] at he
  rw [terminalDrop, ← he]
  exact setIntegral_nonneg measurableSet_Ioc fun q hq =>
    div_nonneg (hn _) (entryMass_pos hm hx hne u hq.1.le).le

end RemovableSingularityLean.Weights
