/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionAreaWulff

/-!
# Wulff area bound for the dyadic growth rate

§3. Compactness on the closed unit ball provides the
uniform coefficient bounds for the Wulff estimate on the punctured
ball. Keep its exponent and the finite area bound on the same radii.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric MeasureTheory FiniteGenus
open scoped RealInnerProductSpace

local notation "K" => closedBall (0 : E3) 1
local notation "P₀" => ball (0 : E3) 1 \ {0}

theorem growth_wulff {F : E3 → E3 → ℝ} {S : Set E3} {l : ℝ} (hl : 0 < l)
    (hf : ∀ y ∈ K, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hh : ∀ y ∈ K, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hb : ∀ y ∈ K, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hell : ∀ y ∈ K, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    (hs : embedded_surface S) (hp : proper_in S P₀) (hstat : stationary F S P₀) :
    ∃ σ C : ℝ, 1 < σ ∧ σ < 2 ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ((surfaceMeasure E3).restrict S) (ball 0 r \ {0}) < ⊤ ∧
      ((surfaceMeasure E3).restrict S).real (ball 0 r \ {0}) ≤ C * r ^ σ := by
  obtain ⟨m,L,hm,hmL,h⟩ := compact_wulff_bounds (G := F)
    (fun y hy n hn => hf y hy n (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)))
    (fun y hy n hn => hl.trans_le (hb y hy n hn))
    (fun y hy n hn w hw hw' =>
      (mul_pos hl (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw'))).trans_le
        (hell y hy n hn w hw))
  obtain ⟨σ,_,hσ,hσ₂,_,_,hpow⟩ := wulff_power_and_stationarity_of_surface hm hmL
  obtain ⟨_,_,_,_,_,_,_,_,harea,_⟩ := hpow (G := F)
    (fun y hy => hh y (ball_subset_closedBall hy))
    (fun y hy => hf y (ball_subset_closedBall hy))
    (fun y hy n hn => (h y (ball_subset_closedBall hy) n hn).1)
    (fun y hy n hn w hw => ((h y (ball_subset_closedBall hy) n hn).2.1 w hw).1)
    (fun y hy n hn => (h y (ball_subset_closedBall hy) n hn).2.2)
    hp.1 hs hstat
  exact ⟨σ,_,hσ,hσ₂,harea⟩

end RemovableSingularityLean.RemovalCriteria
