/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRadialIncrement
public import RemovableSingularityLean.IntrinsicFlux.FluxRadialParts
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.LinearCombination

/-!
# Change of a radial integral between two angles

§5. Transfer the radial derivative on the normal
difference to the old covector. The two boundary terms are kept
with opposite signs. The time interval here is fixed.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory
open scoped Real NNReal ContDiff

local notation "Q" => ℝ × ℝ
local notation "Cov" => E3 →L[ℝ] ℝ

/-- The radial component of the pulled back form P dN. -/
@[expose] noncomputable def fluxRadialForm (P : Q → Cov) (N : Q → E3) (q : Q) : ℝ :=
  P q (deriv (fun u => N (u,q.2)) q.1)

theorem flux_radial_change {P : Q → Cov} {N : Q → E3} {a b θ φ : ℝ} {L : ℝ≥0}
    (hab : a ≤ b)
    (hP : LipschitzOnWith L (fun t => P (t,θ)) (Icc a b))
    (hP' : LipschitzOnWith L (fun t => P (t,φ)) (Icc a b))
    (hN : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 (fun u => N (u,θ)) t)
    (hN' : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 (fun u => N (u,φ)) t) :
    IntervalIntegrable (fluxRadialIncrement P N θ φ) volume a b ∧
    (∫ t in a..b, fluxRadialForm P N (t,φ)) - (∫ t in a..b, fluxRadialForm P N (t,θ)) =
      (∫ t in a..b, fluxRadialIncrement P N θ φ t) +
        (P (b,θ) (N (b,φ) - N (b,θ)) - P (a,θ) (N (a,φ) - N (a,θ))) := by
  let g := fun t => N (t,φ) - N (t,θ)
  let p := fun t => P (t,θ)
  let V := fun t => deriv (fun u => N (u,φ)) t
  let W := fun t => deriv (fun u => N (u,θ)) t
  have hg (t) (ht : t ∈ Icc a b) : ContDiffAt ℝ 1 g t := (hN' t ht).sub (hN t ht)
  obtain ⟨_,hi⟩ := flux_radial_parts_integrable hab hP hg
  have h₀ := (flux_radial_parts_integrable hab hP hN).1
  have h₁ := (flux_radial_parts_integrable hab hP hN').1
  have h₂ := (flux_radial_parts_integrable hab hP' hN').1
  have hd : (∫ t in a..b, p t (V t) - p t (W t)) =
      p b (g b) - p a (g a) - ∫ t in a..b, deriv p t (g t) := by
    refine Eq.trans ?_ (flux_radial_parts hab hP hg)
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    dsimp only [g,p,V,W]
    rw [deriv_fun_sub ((hN' t ht).differentiableAt one_ne_zero)
      ((hN t ht).differentiableAt one_ne_zero),map_sub]
  rw [intervalIntegral.integral_sub h₁ h₀] at hd
  have he : fluxRadialIncrement P N θ φ = fun t =>
      (P (t,φ) (V t) - p t (V t)) - deriv p t (g t) := by
    funext t
    simp only [fluxRadialIncrement,p,g,V,sub_apply]
  rw [he]
  refine ⟨(h₂.sub h₁).sub hi,?_⟩
  rw [intervalIntegral.integral_sub (h₂.sub h₁) hi,intervalIntegral.integral_sub h₂ h₁]
  dsimp only [fluxRadialForm,V,W,p,g] at hd ⊢
  linear_combination hd

end RemovableSingularityLean.IntrinsicFlux
