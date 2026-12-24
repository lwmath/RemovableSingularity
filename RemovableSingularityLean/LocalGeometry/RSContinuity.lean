/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartScale
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Differentiating a rescaling with variable center

§2. The position and normal variables are the only derivative
slots. The center and scale are external parameters. The resulting
operators vary continuously even when the position block degenerates
at scale zero.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

local notation "P" => E3 × E3

/-- Joint continuity of the derivative in center, scale and evaluation
point, without differentiating in either parameter. -/
theorem rs_continuous_jet {Z : Type*} [TopologicalSpace Z] {a : Z}
    {x : Z → E3} {t : Z → ℝ} {p : Z → P} {F : P → ℝ} {k : ℕ}
    (hx : ContinuousAt x a) (ht : ContinuousAt t a) (hp : ContinuousAt p a)
    (hF : ContDiffAt ℝ 3 F (x a + t a • (p a).1, (p a).2)) (hk : k ≤ 3) :
    ContinuousAt (fun z => iteratedFDeriv ℝ k (chartScale F (x z) (t z)) (p z)) a := by
  let B := fun z => (x z + t z • (p z).1, (p z).2)
  have hB : ContinuousAt B a := (hx.add (ht.smul hp.fst)).prodMk hp.snd
  have hL : Continuous chartScaleLinear :=
    Continuous.prod_mapL ℝ
      (continuous_id.smul (continuous_const (y := ContinuousLinearMap.id ℝ E3)))
      (continuous_const (y := ContinuousLinearMap.id ℝ E3))
  let C := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin k => P) (fun _ : Fin k => P) ℝ
  have hC : ContinuousAt (fun z => C (fun _ => chartScaleLinear (t z))) a :=
    C.cont.continuousAt.comp (continuousAt_pi.mpr fun _ => hL.continuousAt.comp ht)
  have hk' : (k : ℕ∞ω) ≤ 3 := by exact_mod_cast hk
  have h := hC.clm_apply ((hF.continuousAt_iteratedFDeriv hk').comp (f := B) (x := a) hB)
  apply h.congr_of_eventuallyEq
  filter_upwards [hB.eventually (hF.eventually (by decide))] with z hz
  exact iteratedFDeriv_chartScale hz hk

/-- Continuity at scale zero gives locally uniform convergence in all
remaining parameters, which need only range over the indicated set. -/
theorem rs_local_limit {Z E : Type*} [TopologicalSpace Z] [MetricSpace E]
    {A : Set Z} {H : ℝ → Z → E}
    (hc : ∀ z ∈ A, ContinuousAt (fun u : ℝ × Z => H u.1 u.2) (0,z)) :
    TendstoLocallyUniformlyOn H (H 0) (𝓝[>] 0) A := by
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε z hz => ?_
  have h₀ : ContinuousAt (fun u : ℝ × Z => H 0 u.2) (0,z) :=
    (hc z hz).comp (x := (0,z)) (f := fun u : ℝ × Z => ((0 : ℝ),u.2))
      (continuous_const.prodMk continuous_snd).continuousAt
  have he : ∀ᶠ u in 𝓝 ((0 : ℝ),z), dist (H 0 u.2) (H u.1 u.2) < ε :=
    (h₀.dist (hc z hz)).eventually_lt continuousAt_const (by simpa only [dist_self] using hε)
  rw [nhds_prod_eq] at he
  obtain ⟨I,hI,V,hV,h⟩ := mem_prod_iff.mp he
  refine ⟨V,mem_nhdsWithin_of_mem_nhds hV,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hI] with t ht
  exact fun y hy => h (show (t,y) ∈ I ×ˢ V from ⟨ht,hy⟩)

end RemovableSingularityLean.LocalGeometry
