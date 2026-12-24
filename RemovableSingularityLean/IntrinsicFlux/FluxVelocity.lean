/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxGradient
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.NormNum

/-!
# An incoming velocity is an active gradient

§5. Some branch realizes the radius at arbitrarily close
incoming times. Its value and derivative at arrival then agree
with the affine radius along the path. Only the incoming side
of the path needs to lie in the surface.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace

private theorem flux_left_contact {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (h : ∃ᶠ t in 𝓝[<] 0, f t = g t) : f 0 = g 0 ∧ a = b := by
  have he := tendsto_nhds_unique_of_frequently_eq hf.continuousAt.continuousWithinAt
    hg.continuousAt.continuousWithinAt h
  refine ⟨he, tendsto_nhds_unique_of_frequently_eq hf.tendsto_slope_zero_left
    hg.tendsto_slope_zero_left ?_⟩
  exact h.mono fun t ht => by rw [zero_add, ht, he]

theorem flux_velocity {S : Set E3} {x v : E3} {γ : ℝ → E3} {s : E3 → ℝ}
    {C : Set (E3 → ℝ)} (hs : embedded_surface S) (hx : x ∈ S)
    (hγ : HasDerivAt γ v 0) (hv : ‖v‖ = 1) (h0 : γ 0 = x)
    (hleft : ∀ᶠ t in 𝓝[<] 0, γ t ∈ S ∧ s (γ t) = s x + t)
    (hC : C.Finite)
    (hu : ∀ u ∈ C, DifferentiableAt ℝ u x ∧ ‖gapBaseGradient S u x‖ = 1)
    (hloc : ∀ᶠ y in 𝓝[S] x, ∃ u ∈ C, s y = u y) :
    ∃ u ∈ C, s x = u x ∧ gapBaseGradient S u x = v := by
  subst x
  have ht : Tendsto γ (𝓝[<] 0) (𝓝[S] (γ 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hγ.continuousAt.continuousWithinAt, hleft.mono fun _ h => h.1⟩
  obtain ⟨u, huc, hfreq⟩ := hC.frequently_exists.mp (ht.eventually hloc).frequently
  obtain ⟨hd, hnorm⟩ := hu u huc
  have hf : ∃ᶠ t in 𝓝[<] 0, u (γ t) = s (γ 0) + t :=
    (hfreq.and_eventually hleft).mono fun _ h => h.1.symm.trans h.2.2
  obtain ⟨he, hder⟩ := flux_left_contact (hd.hasFDerivAt.comp_hasDerivAt 0 hγ)
    ((hasDerivAt_id' (0 : ℝ)).const_add (s (γ 0))) hf
  refine ⟨u, huc, by simpa only [Function.comp_apply, add_zero] using he.symm, ?_⟩
  obtain ⟨g, hg⟩ := hs _ hx
  obtain ⟨_, _, _, ho⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have hzero : ∀ᶠ t in 𝓝[<] 0, g (γ t) = 0 := by
    filter_upwards [hleft, hγ.continuousAt.continuousWithinAt.eventually hg.2.2] with t hl he'
    exact he'.mp hl.1
  have hgd : DifferentiableAt ℝ g (γ 0) := hg.1.contDiffAt.differentiableAt (by decide)
  have htan := (ho v).mp (flux_left_contact (hgd.hasFDerivAt.comp_hasDerivAt 0 hγ)
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)) hzero.frequently).2
  have hvu : ⟪gapBaseGradient S u (γ 0), v⟫ = 1 := by
    rw [higher_gradient_local hs hx hg hd, inner_sub_left, real_inner_smul_left, htan,
      mul_zero, sub_zero, inner_gradient_left, hder]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply (sq_eq_zero_iff).mp
  rw [norm_sub_sq_real, hnorm, hv, hvu]
  norm_num

end RemovableSingularityLean.IntrinsicFlux
