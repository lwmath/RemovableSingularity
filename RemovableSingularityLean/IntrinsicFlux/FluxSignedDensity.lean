/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPolarCorrection
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Signed density in polar coordinates

§5. The angular coefficient records the orientation
of the frame. Taking derivatives in fixed parameter directions
gives measurable factors for the signed density.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace

local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "Q" => ℝ × ℝ
local notation "D" => fderiv ℝ

/-- The weighted signed contribution of the exterior and radial derivatives. -/
@[expose] noncomputable def fluxSignedDensity (F : E3 → E3 → ℝ) (S : Set E3)
    (A : Q → E3 × E3) (ν : E3 → E3) (B : Data → Cov) (β : E3 × E3 → Cov)
    (f : E3 → ℝ) (l : ℝ) (q : Q) : ℝ :=
  let X := fun z => (A z).1
  let N := ν ∘ X
  let e := fun z => fluxOrientedFrame (N z) (A z).2
  let H := fun z => B ((X z,N z),e z)
  let a := fun z => fluxRadialA F S (X z) (A z).2
  let J := ⟪D X q (0,1),e q 1⟫
  f (X q)^2 * ((D H q (1,0) (D N q (0,1)) - D H q (0,1) (D N q (1,0))) / J +
    (D a q (1,0) - β (X q,N q) (D N q (0,1)) / J) / (l + q.1))

theorem flux_signed_measurable {F : E3 → E3 → ℝ} {S : Set E3} {A : Q → E3 × E3}
    {ν : E3 → E3} {B : Data → Cov} {β : E3 × E3 → Cov} {f : E3 → ℝ} {l : ℝ} {I : Set Q}
    (hI : MeasurableSet I) (hA : ContinuousOn A I) (hn : ContinuousOn (fun q => ν (A q).1) I)
    (hf : ContinuousOn (fun q => f (A q).1) I) (hb : Continuous β) :
    AEMeasurable (fluxSignedDensity F S A ν B β f l) (volume.restrict I) := by
  let X := fun z => (A z).1
  let N := ν ∘ X
  let e := fun z => fluxOrientedFrame (N z) (A z).2
  let H := fun z => B ((X z,N z),e z)
  let a := fun z => fluxRadialA F S (X z) (A z).2
  let μ := volume.restrict I
  have he : ContinuousOn (fun q => e q 1) I :=
    (tubeCrossL.continuous.comp_continuousOn hn).clm_apply hA.snd
  have hJ : AEMeasurable (fun q => ⟪D X q (0,1),e q 1⟫) μ :=
    (measurable_fderiv_apply_const ℝ X (0,1)).aemeasurable.inner (he.aemeasurable hI)
  have hev : Continuous (fun p : Cov × E3 => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hN (v : Q) : AEMeasurable (fun q => D N q v) μ :=
    (measurable_fderiv_apply_const ℝ N v).aemeasurable
  have hH (u v : Q) : AEMeasurable (fun q => D H q u (D N q v)) μ :=
    hev.measurable.comp_aemeasurable
      ((measurable_fderiv_apply_const ℝ H u).aemeasurable.prodMk (hN v))
  have hβ : AEMeasurable (fun q => β (X q,N q) (D N q (0,1))) μ :=
    hev.measurable.comp_aemeasurable
      (((hb.comp_continuousOn (hA.fst.prodMk hn)).aemeasurable hI).prodMk (hN (0,1)))
  have ha : AEMeasurable (fun q => D a q (1,0)) μ :=
    (measurable_fderiv_apply_const ℝ a (1,0)).aemeasurable
  have hl : AEMeasurable (fun q : Q => l + q.1) μ :=
    (measurable_const.add measurable_fst).aemeasurable
  exact ((hf.aemeasurable hI).pow_const 2).mul
    ((((hH (1,0) (0,1)).sub (hH (0,1) (1,0))).div hJ).add ((ha.sub (hβ.div hJ)).div hl))

end RemovableSingularityLean.IntrinsicFlux
