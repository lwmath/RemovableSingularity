/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPrimitiveDeriv
import RemovableSingularityLean.IntrinsicFlux.FluxRadialRegular
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Ring

/-!
# Boundary traces of the polar form

§5. At angles of differentiability the upper term
is the covector on the derivative of the terminal normal. There
is no derivative of the stopping time on the inner boundary.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory
open scoped Real NNReal ContDiff

local notation "Q" => ℝ × ℝ
local notation "Cov" => E3 →L[ℝ] ℝ

theorem flux_end_form_eq (P : Q → Cov) {N : Q → E3} {T : ℝ → ℝ} (a : ℝ) {θ : ℝ}
    (ht : DifferentiableAt ℝ T θ) (hn : DifferentiableAt ℝ N (T θ,θ)) :
    fluxEndForm P N a T θ =
      P (T θ,θ) (deriv (fun φ => N (T φ,φ)) θ) - P (a,θ) (deriv (fun φ => N (a,φ)) θ) := by
  let L := fderiv ℝ N (T θ,θ)
  have he : deriv (fun φ => N (T φ,φ)) θ = L (deriv T θ,1) :=
    (hn.hasFDerivAt.comp_hasDerivAt_of_eq θ (ht.hasDerivAt.prodMk (hasDerivAt_id' _)) rfl).deriv
  have ha : deriv (fun φ => N (T θ,φ)) θ = L (0,1) :=
    (hn.hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))).deriv
  have hr : deriv (fun t => N (t,θ)) (T θ) = L (1,0) :=
    (hn.hasFDerivAt.comp_hasDerivAt_of_eq (T θ)
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)) rfl).deriv
  have h : (deriv T θ,1) = deriv T θ • ((1,0) : Q) + (0,1) := by ext <;> simp
  dsimp only [fluxEndForm,fluxAngularForm,fluxRadialForm]
  rw [he,ha,hr,h,map_add,map_smul,map_add,map_smul,smul_eq_mul]
  ring

theorem flux_end_integrable {P : Q → Cov} {N : Q → E3} {T : ℝ → ℝ}
    {a b c d : ℝ} {L K : ℝ≥0}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hP : LipschitzOnWith L P (Icc a b ×ˢ Icc c d))
    (hn : ∀ z ∈ Icc a b ×ˢ Icc c d, ContDiffAt ℝ 1 N z)
    (hT : LipschitzOnWith K T (Icc c d)) (hm : MapsTo T (Icc c d) (Icc a b)) :
    IntervalIntegrable (fluxEndForm P N a T) volume c d := by
  have ha : ContinuousOn (fluxAngularForm P N) (Icc a b ×ˢ Icc c d) := by
    have hc : ContinuousOn (fun q => fderiv ℝ N q (0,1)) (Icc a b ×ˢ Icc c d) :=
      fun q hq => (((hn q hq).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const).continuousWithinAt
    refine (hP.continuousOn.clm_apply hc).congr ?_
    intro q hq
    have h : HasDerivAt (fun φ => (q.1,φ)) (0,1) q.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    exact congrArg (P q) (((hn q hq).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      q.2 h).deriv
  have he : MapsTo (fun θ => (T θ,θ)) (Icc c d) (Icc a b ×ˢ Icc c d) :=
    fun _ h => ⟨hm h,h⟩
  have h0 : MapsTo (fun θ => (a,θ)) (Icc c d) (Icc a b ×ˢ Icc c d) :=
    fun _ h => ⟨left_mem_Icc.mpr hab,h⟩
  have hτ := hT.continuousOn.prodMk continuousOn_id
  have hA := (ha.comp hτ he).sub (ha.comp (continuousOn_const.prodMk continuousOn_id) h0)
  have hR := (flux_radial_regular hP hn).1.comp hτ he
  have hd : AbsolutelyContinuousOnInterval T c d :=
    (show LipschitzOnWith K T (uIcc c d) by rwa [uIcc_of_le hcd]).absolutelyContinuousOnInterval
  rw [← uIcc_of_le hcd] at hR
  exact (hA.intervalIntegrable_of_Icc hcd).add (hd.intervalIntegrable_deriv.continuousOn_mul hR)

end RemovableSingularityLean.IntrinsicFlux
