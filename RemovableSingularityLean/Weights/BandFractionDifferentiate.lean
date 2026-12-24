/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFractionSmooth
public import RemovableSingularityLean.Weights.BandFractionJump
public import RemovableSingularityLean.Weights.BandActiveError
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiation under the admitted fraction integral

§6. Joint regularity up to both fraction endpoints gives
an integrable derivative on the entire interval.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {s : Finset ℝ} {m k : ℝ → ℝ} {L J θ T d A D : ℝ}
variable {P : Bilin} {Y : ℝ → E3} {y : ℝ} {C : ℝ}
variable {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3}
  {p n : E3 → E3} {a : ℝ → E3 → ℝ} {W : E3 → ℝ}
open InnerProductSpace
variable {F : E3 → E3 → ℝ} {ν : E3} {V Z : ℝ → E3} {ε B : ℝ}

theorem band_fraction_differentiate (hk : ContDiff ℝ 1 k) (hi : Integrable k)
    {σ m t : E3 → ℝ} (hσ : ContDiffAt ℝ 1 σ x)
    (hm : ContDiffAt ℝ 1 m x) (ht : ContDiffAt ℝ 1 t x)
    (hs : 0 < σ x) (hp : 0 < m x) (htp : 0 < t x) (θ : ℝ) :
    let f := fun (z : E3) (r : ℝ) =>
      k (-log ((σ z + r * m z) * t z ^ θ)) * (m z / (σ z + r * m z))
    let df := fun r => fderiv ℝ (fun z => f z r) x
    IntegrableOn df (Ioc 0 1) ∧ HasFDerivAt (fun z => bandJump k θ (σ z) (m z) (t z))
      (∫ r in Ioc 0 1, df r) x := by
  intro f df
  obtain ⟨U,hU,ho,hf⟩ := band_fraction_smooth hk hσ hm ht hs hp htp θ
  have hc : ContinuousOn df (Icc 0 1) := by
    refine (hf.fderiv_left ho (n := 0)).continuousOn.comp
      (f := fun r : ℝ => (x,r)) (continuous_const.prodMk continuous_id).continuousOn ?_
    exact fun _ hr => ⟨mem_of_mem_nhds hU,hr⟩
  refine ⟨(hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self,?_⟩
  have hd := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume) (f := f)
    (s := Ioc 0 1) hU isCompact_Icc measure_Ioc_lt_top.ne Ioc_subset_Icc_self hf
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hσ.continuousAt.eventually (lt_mem_nhds hs),
    hm.continuousAt.eventually (lt_mem_nhds hp),ht.continuousAt.eventually (lt_mem_nhds htp)]
    with z hz hz' hz''
  exact band_fraction_jump hk.continuous hi hz hz' hz'' θ

end RemovableSingularityLean.Weights
