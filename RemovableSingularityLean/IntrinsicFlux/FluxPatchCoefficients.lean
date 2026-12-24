/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteData
import RemovableSingularityLean.IntrinsicFlux.FluxScalePatch
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.NormNum

/-!
# Uniform coefficients on translated and scaled patches

§5. The position map contracts distances on the product
of the half ball and the allowed area vectors. The mixed trace carries
one additional factor of the scale, including at scale zero.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric LocalGeometry RemovalCriteria

local notation "W" => Set.prod (closedBall (0 : E3) (1 / 2))
  (closedBall (0 : E3) 2 ⊓ Set.ofPred (fun z : E3 => 1 ≤ ‖z‖))

theorem flux_patch_coefficients {F : E3 → E3 → ℝ}
    (hf : ∀ y ∈ ball (0 : E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {c : E3} {τ : ℝ}, ‖c‖ + |τ| / 2 ≤ 1 / 2 →
    let G := fun y : E3 => F (c + τ • y)
    (∀ z ∈ W, ‖fderiv ℝ (fderiv ℝ (G z.1)) z.2‖ ≤ M ∧ |mixedNormalTrace G z.1 z.2| ≤ M) ∧
    ∀ z ∈ W, ∀ w ∈ W,
      ‖fderiv ℝ (fderiv ℝ (G z.1)) z.2 - fderiv ℝ (fderiv ℝ (G w.1)) w.2‖ ≤ M * dist z w ∧
      |mixedNormalTrace G z.1 z.2 - mixedNormalTrace G w.1 w.2| ≤ M * dist z w := by
  obtain ⟨M,hM,hsize,hlip⟩ := white_coefficient_bounds hf
  refine ⟨M,hM,?_⟩
  intro c τ hc G
  obtain ⟨hτ,hmap,_⟩ := flux_scale_patch hc
  let T := fun z : E3 × E3 => (c + τ • z.1,z.2)
  have hT (z) (hz : z ∈ W) : T z ∈ Set.prod (closedBall (0 : E3) (1 / 2))
      (closedBall (0 : E3) 3 ⊓ Set.ofPred (fun v : E3 => 1 ≤ ‖v‖)) :=
    ⟨hmap hz.1, closedBall_subset_closedBall (by norm_num) hz.2.1, hz.2.2⟩
  have htrace (z : E3 × E3) :
      mixedNormalTrace G z.1 z.2 = τ * mixedNormalTrace F (T z).1 (T z).2 := by
    change mixedNormalTrace (fun y => F (c + τ • y)) z.1 z.2 =
      τ * mixedNormalTrace F (c + τ • z.1) z.2
    rw [mixedNormalTrace_dilate (fun y => F (c + y)) τ z.1 z.2]
    unfold mixedNormalTrace
    simp only [fderiv_comp_add_left (f := fun y => gradient (F y) z.2)]
  have hscale (a : ℝ) : |τ * a| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hτ
  constructor
  · intro z hz
    obtain ⟨h₁,h₂⟩ := hsize (T z) (hT z hz)
    rw [htrace]
    exact ⟨h₁,(hscale _).trans h₂⟩
  intro z hz w hw
  have hd : dist (T z) (T w) ≤ dist z w := by
    rw [Prod.dist_eq, Prod.dist_eq]
    refine max_le_max ?_ le_rfl
    change dist (c + τ • z.1) (c + τ • w.1) ≤ dist z.1 w.1
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
      dist_eq_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) hτ
  have hd' := mul_le_mul_of_nonneg_left hd (zero_le_one.trans hM)
  obtain ⟨h₁,h₂⟩ := hlip (T z) (hT z hz) (T w) (hT w hw)
  rw [htrace, htrace, ← mul_sub]
  exact ⟨h₁.trans hd', (hscale _).trans (h₂.trans hd')⟩

end RemovableSingularityLean.IntrinsicFlux
