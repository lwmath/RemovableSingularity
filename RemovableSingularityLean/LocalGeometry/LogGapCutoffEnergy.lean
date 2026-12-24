/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapBaseArea
public import RemovableSingularityLean.LocalGeometry.LogGapChart
public import Mathlib.Analysis.Matrix.Normed
import RemovableSingularityLean.LocalGeometry.LogGapJetContinuity
import RemovableSingularityLean.LocalGeometry.LogGapVariation
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Cutoff energies on a regular comparison patch

§2. For the right side, the covectors of a
Lipschitz cutoff lie in a fixed closed ball. The energy integrand is
continuous in position and covector on the compact support times this
ball. On a positive patch the logarithmic gradient is continuous.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter MeasureTheory Metric
open scoped NNReal Matrix.Norms.Frobenius

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {s : Set Plane} {X : Plane → Space} {e : Plane → Plane ≃L[ℝ] Plane}
  {A : Plane → Shape} {φ h : Plane → ℝ} {K : ℝ≥0}

private theorem integrableOn_gap_fderiv {k : Set Plane}
    {F : Plane × (Plane →L[ℝ] ℝ) → ℝ} {μ : Measure Plane}
    (hs : IsOpen s) (hφ : LipschitzOnWith K φ s) (hk : IsCompact k) (hks : k ⊆ s)
    (hμ : μ k < ⊤) (hF : ContinuousOn F (s ×ˢ univ)) :
    IntegrableOn (fun x => F (x, fderiv ℝ φ x)) k μ := by
  classical
  let C := k ×ˢ closedBall (0 : Plane →L[ℝ] ℝ) K
  have hc : IsCompact C := hk.prod (isCompact_closedBall _ _)
  have hcF : ContinuousOn F C := hF.mono (prod_mono hks (subset_univ _))
  have hmem (x) (hx : x ∈ k) : (x, fderiv ℝ φ x) ∈ C :=
    ⟨hx, mem_closedBall_zero_iff.mpr
      (norm_fderiv_le_of_lipschitzOn ℝ (hs.mem_nhds (hks hx)) hφ)⟩
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hcF
  refine IntegrableOn.of_bound hμ ?_ M ?_
  · have hm := (hcF.measurable_piecewise (g := fun _ => 0) continuousOn_const
      hc.measurableSet).comp (measurable_id.prodMk (measurable_fderiv ℝ φ))
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    exact piecewise_eq_of_mem _ _ _ (hmem x hx)
  · filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    exact hM _ (hmem x hx)

private theorem continuousOn_gap_raise_prod
    (he : ∀ v, ContinuousOn (fun x => (e x).symm v) s) :
    ContinuousOn (fun p : Plane × (Plane →L[ℝ] ℝ) => gapRaise (e p.1).symm p.2)
      (s ×ˢ univ) := by
  let g (p : Plane × (Plane →L[ℝ] ℝ)) := gapRaise (e p.1).symm p.2
  have hc : ContinuousOn (fun p j => g p j) (s ×ˢ univ) := by
    refine continuousOn_pi.mpr fun j => ?_
    have hf := he (EuclideanSpace.basisFun (Fin 2) ℝ j)
    have hfst : MapsTo Prod.fst (s ×ˢ (univ : Set (Plane →L[ℝ] ℝ))) s := fun _ hx => hx.1
    refine (continuousOn_snd.clm_apply (hf.comp' continuousOn_fst hfst)).congr ?_
    intro p _
    exact (EuclideanSpace.inner_basisFun_real (Fin 2) (g p) j).symm.trans (inner_gapRaise _ _ _)
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn hc

/-- Finite cutoff energy on compact subsets inside a patch. The
function need not be supported in this particular patch. -/
theorem integrableOn_gap_cutoff_compact {k : Set Plane}
    (hs : IsOpen s) (hX : ContDiffOn ℝ 2 X s)
    (he : ∀ v, ContinuousOn (fun x => (e x).symm v) s)
    (hA : ContinuousOn A s) (hφ : LipschitzOnWith K φ s)
    (hk : IsCompact k) (hks : k ⊆ s) :
    IntegrableOn (fun x => ‖gapRaise (e x).symm (fderiv ℝ φ x)‖ ^ 2 +
      (1 + ‖A x‖ ^ 2) * φ x ^ 2) k (gapParamArea X) := by
  let R := fun x => gapRaise (e x).symm
  have hμ := gapParamArea_lt_top hk fun x hx =>
    (hX.contDiffAt (hs.mem_nhds (hks hx))).of_le (by decide)
  let F (p : Plane × (Plane →L[ℝ] ℝ)) :=
    ‖R p.1 p.2‖ ^ 2 + (1 + ‖A p.1‖ ^ 2) * φ p.1 ^ 2
  have hF : ContinuousOn F (s ×ˢ univ) := by
    have hval : ContinuousOn (fun x => (1 + ‖A x‖ ^ 2) * φ x ^ 2) s :=
      (continuousOn_const.add (hA.norm.pow 2)).mul (hφ.continuousOn.pow 2)
    exact ((continuousOn_gap_raise_prod he).norm.pow 2).add
      (hval.comp' continuousOn_fst (fun _ hx => hx.1))
  exact integrableOn_gap_fderiv hs hφ hk hks hμ hF

/-- Finite right-hand energy for a compactly supported Lipschitz cutoff.
Only the values and derivatives on the open chart enter the integral. -/
theorem integrableOn_gap_cutoff_energy
    (hs : IsOpen s) (hX : ContDiffOn ℝ 2 X s)
    (he : ∀ v, ContinuousOn (fun x => (e x).symm v) s)
    (hA : ContinuousOn A s) (hφ : LipschitzOnWith K φ s)
    (hc : HasCompactSupport (s.domRestrict φ)) :
    IntegrableOn (fun x => ‖gapRaise (e x).symm (fderiv ℝ φ x)‖ ^ 2 +
      (1 + ‖A x‖ ^ 2) * φ x ^ 2) s (gapParamArea X) := by
  let R := fun x => gapRaise (e x).symm
  obtain ⟨k, hk, hks, hz⟩ := gapTestJet_support (T := fun _ => Plane) hs hc R
  refine (integrableOn_gap_cutoff_compact hs hX he hA hφ hk hks).of_forall_sdiff_eq_zero
    hs.measurableSet ?_
  intro x hx
  have h₁ : φ x = 0 := congrArg Prod.fst (hz x hx)
  have h₂ : gapRaise (e x).symm (fderiv ℝ φ x) = 0 := congrArg Prod.snd (hz x hx)
  simp only [h₁, h₂, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]

/-- On the positive patch the log-gradient term is measurable for any
parameter measure, without any smoothness assumption on the cutoff. -/
theorem aestronglyMeasurable_gap_log_energy {μ : Measure Plane}
    (hs : IsOpen s) (he : ∀ v, ContinuousOn (fun x => (e x).symm v) s)
    (hh : ContDiffOn ℝ 1 h s) (hp : ∀ x ∈ s, 0 < h x)
    (hφ : LipschitzOnWith K φ s) :
    AEStronglyMeasurable (fun x => φ x ^ 2 *
      ‖gapRaise (e x).symm (fderiv ℝ (fun y => Real.log (h y)) x)‖ ^ 2) (μ.restrict s) := by
  have hlog := hh.log (fun x hx => (hp x hx).ne')
  have hg := (continuousOn_gapTestJet hs he hlog).snd
  exact ((hφ.continuousOn.pow 2).mul (hg.norm.pow 2)).aestronglyMeasurable hs.measurableSet

end RemovableSingularityLean.LocalGeometry
