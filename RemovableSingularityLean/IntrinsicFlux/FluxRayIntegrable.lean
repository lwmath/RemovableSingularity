/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRayIdentity
public import RemovableSingularityLean.IntrinsicFlux.FluxTestRadial
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Integrability of the radial flux on a rectangle

§5. Only the radial derivative of the
Lipschitz test needs an almost everywhere argument. The positive
angular density keeps the denominator of the polar defect nonzero.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory OneSidedCurvature
open scoped Real RealInnerProductSpace ContDiff NNReal

local notation "Q" => ℝ × ℝ
local notation "Cov" => E3 →L[ℝ] ℝ

theorem flux_ray_integrable {A : Q → E3 × E3} {a : Q → ℝ} {ν : E3 → E3}
    {β : E3 × E3 → Cov} {f : E3 → ℝ} {l b : ℝ} {L : ℝ≥0}
    (hl : 0 < l) (hβ : ContDiff ℝ ∞ β) (ε : ℝ) :
    let J := Icc l b ×ˢ Icc (-π) π
    let N := ν ∘ (fun z => (A z).1)
    LipschitzOnWith L (fun q => f (A q).1) J →
    (∀ q ∈ J, ContDiffAt ℝ 1 A q ∧ ContDiffAt ℝ 1 N q ∧ ContDiffAt ℝ 1 a q ∧
      0 < fluxPolarDensity A q) →
    IntegrableOn (fluxTestDensity A a f l) J ∧ IntegrableOn (fluxDefectDensity A a f l) J ∧
      IntegrableOn (fluxTurningDensity A ν β f l ε) J ∧ ContinuousOn (fluxRayEnd A a f l) J := by
  intro J N hf h
  have hc : IsCompact J := isCompact_Icc.prod isCompact_Icc
  have hs : ContinuousOn (fun q : Q => l + q.1) J := continuousOn_const.add continuousOn_fst
  have hs' (q) (hq : q ∈ J) : l + q.1 ≠ 0 := (add_pos hl (hl.trans_le hq.1.1)).ne'
  have ha : ContinuousOn a J :=
    fun q hq => (h q hq).2.2.1.continuousAt.continuousWithinAt
  have hw : ContinuousOn (massAngular A) J :=
    fun q hq => (((h q hq).1.continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  have he (q) (hq : q ∈ J) : fluxPolarDensity A q = ‖(massAngular A q).1‖ := by
    unfold fluxPolarDensity
    rw [((h q hq).1.differentiableAt one_ne_zero).hasFDerivAt.fst.fderiv]
    rfl
  have hj : ContinuousOn (fluxPolarDensity A) J := hw.fst.norm.congr he
  have hn (q) (hq : q ∈ J) : ‖(massAngular A q).1‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ ((h q hq).2.2.2.trans_eq (he q hq)).ne'
  have hu : ContinuousOn (fluxPolarError A l) J :=
    ((hw.snd.inner (𝕜 := ℝ) hw.fst).div (hw.fst.norm.pow 2) hn).sub
      (continuousOn_const.div hs hs')
  have hf₂ := hf.continuousOn.pow 2
  refine ⟨?_,((((hf₂.mul ha).div hs hs').mul hu).mul hj).integrableOn_compact hc,
    ?_,hf₂.mul ((ha.mul hj).div hs hs')⟩
  · have hp : ContinuousOn (fun q => 2 * f (A q).1 * a q / (l + q.1)) J :=
      ((continuousOn_const.mul hf.continuousOn).mul ha).div hs hs'
    exact ((flux_test_radial hf).1.continuousOn_mul hp hc).mul_continuousOn hj hc
  have hX : ContinuousOn (fun q => (A q).1) J :=
    fun q hq => (h q hq).1.continuousAt.fst.continuousWithinAt
  have hN : ContinuousOn N J :=
    fun q hq => (h q hq).2.1.continuousAt.continuousWithinAt
  have hd : ContinuousOn (fun q => fderiv ℝ N q (0,1)) J :=
    fun q hq => (((h q hq).2.1.continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  have hB := (hβ.continuous.comp_continuousOn (hX.prodMk hN)).clm_apply hd
  exact ((hf₂.mul (continuousOn_const.mul hB)).div hs hs').integrableOn_compact hc

end RemovableSingularityLean.IntrinsicFlux
