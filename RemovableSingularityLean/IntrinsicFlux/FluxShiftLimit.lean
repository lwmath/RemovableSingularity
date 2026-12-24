/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftMap
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Measurable derivative along forward shifts

§5. Evaluate the difference quotients at a fixed
sequence of positive times decreasing to zero. On every local
trajectory with a derivative, the limit gives that derivative.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory

theorem flux_shift_limit {R : ℝ → E3 → E3 → Prop} (hm : FluxShiftMap R)
    {N : E3 → E3} (hn : Measurable N) :
    ∃ v : E3 → E3, Measurable v ∧ ∀ x : E3, ∀ γ : ℝ → E3, ∀ y : E3,
      (∀ᶠ t in 𝓝[>] (0:ℝ), R t x (γ t)) → γ 0 = x → HasDerivAt (N ∘ γ) y 0 → v x = y := by
  let t := fun n : ℕ => 1 / ((n : ℝ) + 1)
  let q := fun n x => (t n)⁻¹ • (N (fluxShiftPoint R (t n,x)) - N x)
  have hq (n : ℕ) : StronglyMeasurable (q n) := by
    have hp : Measurable (fun x => N (fluxShiftPoint R (t n,x))) :=
      hn.comp (hm.2.1.comp (measurable_const.prodMk measurable_id))
    exact ((hp.sub hn).const_smul (t n)⁻¹).stronglyMeasurable
  refine ⟨fun x => limUnder atTop (q · x),(StronglyMeasurable.limUnder hq).measurable,?_⟩
  intro x γ y hγ hx hd
  have ht : Tendsto t atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun _ => Nat.one_div_pos_of_nat⟩
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.comp ht
  apply Tendsto.limUnder_eq
  refine hs.congr' ?_
  filter_upwards [ht.eventually hγ] with n hn'
  have he := ((hm.2.2.1 _ _ _).mp hn').2
  simp only [Function.comp_apply,slope_def_module,sub_zero,hx,q,he]

end RemovableSingularityLean.IntrinsicFlux
