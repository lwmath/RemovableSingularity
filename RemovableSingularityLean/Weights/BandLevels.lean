/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Choosing every level before the band limit

§6. The first coefficient may be prescribed arbitrarily
small. The later coefficients meet both ratio bounds, including the
extra coefficient for the last moment. The three estimates hold at
one threshold for all counts.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real
open scoped Topology

theorem band_levels {α c η ϑ : ℝ} (hϑ : 0 < ϑ) (ha : ϑ < α) (hη : η < 1)
    (hc : 0 < c) (hu : c ≤ 1 / 6) (hc' : c < (1/1000) * η / 8) :
    ∃ N : ℕ, 0 < N ∧ (∀ i < N, ϑ < bandExponent α c i) ∧
      ϑ / 2 ≤ bandExponent α c N ∧ bandExponent α c N ≤ ϑ ∧
      N * c ≤ log (2 * α / ϑ) ∧
      (∑ i ∈ Finset.range N, c * bandExponent α c i) = α - bandExponent α c N ∧
      ∀ D : ℝ, 0 < D → ∃ δ : ℕ → ℝ, δ 1 = D ∧ (∀ i, 0 < δ i) ∧
        (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ min (1/4) ((1/1000 + 1/20) * ϑ / 12)) ∧
        ∀ τ : ℝ, 0 < τ → ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.Icc 1 N,
          let L := δ i * M
          let p := bandIntermediate L
          p / bandCutoff L < τ ∧ exp (c * L) * bandLength L / p < τ ∧
            p * exp (3 * (δ (i+1) * M) / ϑ) < τ := by
  obtain ⟨N,hn,hmin,hl,hr,hlog,hsum⟩ := band_stop hϑ ha hc hu
  refine ⟨N,hn,hmin,hl,hr,hlog,hsum,?_⟩
  intro D hD
  let q := min (1/4 : ℝ) ((1/1000 + 1/20) * ϑ / 12)
  have hq : 0 < q := by unfold q; positivity
  let δ := fun i : ℕ => D * q ^ (i - 1)
  have hd (i : ℕ) : 0 < δ i := mul_pos hD (pow_pos hq _)
  have hstep (i : ℕ) (hi : 1 ≤ i) : δ (i+1) / δ i ≤ q := by
    refine (div_le_iff₀ (hd i)).mpr ?_
    unfold δ
    rw [show i+1-1 = i-1+1 by omega, pow_succ]
    exact le_of_eq (by ac_rfl)
  refine ⟨δ,by simp [δ],hd,hstep,?_⟩
  intro τ hτ
  refine (Finset.eventually_all _).mpr ?_
  intro i hi
  obtain ⟨h₁,h₂,h₃⟩ := band_scale_limits (hd i) hϑ hη hc' (hstep i (Finset.mem_Icc.mp hi).1)
  exact (h₁.eventually (gt_mem_nhds hτ)).and
    ((h₂.eventually (gt_mem_nhds hτ)).and (h₃.eventually (gt_mem_nhds hτ)))

end RemovableSingularityLean.Weights
