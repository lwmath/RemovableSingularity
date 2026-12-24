/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.Foundations.Variation
import RemovableSingularityLean.RemovalCriteria.FlowRegularity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.NormNum

/-!
# Displacement and spatial differential of a C¹ flow

§2. The variational equation gives a jointly continuous
time derivative for the spatial differential. A parameter-dependent
mean value estimate then controls both difference quotients, without
taking a second spatial derivative of the generator.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology RemovalCriteria
open scoped Manifold

/-- Velocity quotient of the deformation and its spatial differential,
extended by the generator and its derivative at time zero. -/
@[expose] noncomputable def ncSecant (Φ : ℝ → E3 → E3) (Y : E3 → E3)
    (u : ℝ × E3) : E3 × (E3 →L[ℝ] E3) :=
  if u.1 = 0 then (Y u.2, fderiv ℝ Y u.2)
  else u.1⁻¹ • ((Φ u.1 u.2, fderiv ℝ (Φ u.1) u.2) - (u.2, ContinuousLinearMap.id ℝ E3))

private theorem nc_parameter_limit {X J : Type*} [TopologicalSpace X]
    [NormedAddCommGroup J] [NormedSpace ℝ J] {F V : ℝ → X → J} {x : X} {δ : ℝ}
    (hδ : 0 < δ) (hc : ContinuousAt (Function.uncurry V) (0,x))
    (hd : ∀ s ∈ Ioo (-δ) δ, ∀ y, HasDerivAt (fun t => F t y) (V s y) s) :
    ContinuousAt (fun u : ℝ × X => if u.1 = 0 then V 0 u.2
      else u.1⁻¹ • (F u.1 u.2 - F 0 u.2)) (0,x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨η,hη,hηε⟩ := exists_between hε
  have hn := Metric.tendsto_nhds.mp hc η hη
  rw [nhds_prod_eq] at hn
  obtain ⟨I,hI,W,hW,h⟩ := mem_prod_iff.mp hn
  obtain ⟨a,b,h₀,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hI (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ))
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (isOpen_Ioo.mem_nhds h₀) hW] with u hu
  rcases u with ⟨t,y⟩
  have hb (s : ℝ) (hs : s ∈ Ioo a b) : dist (V s y) (V 0 x) < η :=
    h (show (s,y) ∈ I ×ˢ W from ⟨(hr hs).1,hu.2⟩)
  simp only [ite_true]
  split
  · exact (hb 0 h₀).trans hηε
  · next ht =>
    let v := V 0 x
    have H := (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => F s y - s • v) (f' := fun s => V s y - v)
      (fun s hs => ((hd s (hr hs).2 y).sub
        (by simpa only [one_smul] using (hasDerivAt_id' s).smul_const v :
          HasDerivAt (fun r : ℝ => r • v) v s)).hasDerivWithinAt)
      (fun s hs => (dist_eq_norm _ _).symm.le.trans (hb s hs).le) h₀ hu.1
    rw [zero_smul, sub_zero, sub_zero, sub_right_comm] at H
    refine lt_of_le_of_lt ?_ hηε
    rw [dist_eq_norm, ← inv_smul_smul₀ ht (V 0 x), ← smul_sub, norm_smul, norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.mpr ht), mul_comm]
    exact H

local notation "I₃" => 𝓘(ℝ, E3)

variable {Y : E3 → E3} {Φ : ℝ → E3 → E3} {δ : ℝ}

/-- Spatial regularity with joint continuity of the first jet. -/
theorem nc_flow_jet (hY : ContDiff ℝ 1 Y) (hky : HasCompactSupport Y)
    (hδ : 0 < δ) (h₀ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (I := I₃) (fun t => Φ t x) Y (Ioo (-δ) δ)) :
    (∀ t ∈ Ioo (-δ) δ, ContDiff ℝ 1 (Φ t)) ∧
    ContinuousOn (fun p : ℝ × E3 => (Φ p.1 p.2, fderiv ℝ (Φ p.1) p.2))
      (Ioo (-δ) δ ×ˢ univ) := by
  have hc := euclideanFlowRegularity_of_contDiff hY hky δ Φ hδ h₀ hf
  have ha (p : ℝ × E3) (hp : p.1 ∈ Ioo (-δ) δ) :
      ContDiffAt ℝ 1 (Function.uncurry Φ) p :=
    hc.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩)
  refine ⟨fun t ht => contDiff_iff_contDiffAt.mpr fun x =>
    (ha (t,x) ht).comp (f := fun z => (t,z)) x
      (contDiffAt_const.prodMk contDiffAt_id), hc.continuousOn.prodMk ?_⟩
  intro p hp
  have hg : ContDiffAt ℝ 1 (Function.uncurry fun q : ℝ × E3 => Φ q.1) (p,p.2) :=
    (ha p hp.1).comp (f := fun q : (ℝ × E3) × E3 => (q.1.1,q.2)) (p,p.2)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (hg.fderiv (m := 0) contDiffAt_snd (by norm_num)).continuousAt.continuousWithinAt

/-- First-order convergence of flow difference quotients in both
the position and spatial differential slots. -/
theorem nc_flow_secant (hY : ContDiff ℝ 1 Y) (hky : HasCompactSupport Y)
    (hδ : 0 < δ) (h₀ : Φ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (I := I₃) (fun t => Φ t x) Y (Ioo (-δ) δ)) (x : E3) :
    ContinuousAt (ncSecant Φ Y) (0,x) := by
  obtain ⟨hφ,hj⟩ := nc_flow_jet hY hky hδ h₀ hf
  let F := fun t y => (Φ t y,fderiv ℝ (Φ t) y)
  let V := fun t y => (Y (Φ t y),(fderiv ℝ Y (Φ t y)).comp (fderiv ℝ (Φ t) y))
  have hd (t) (ht : t ∈ Ioo (-δ) δ) (y) :
      HasDerivAt (fun s => F s y) (V t y) t := by
    have hp : HasDerivAt (fun s => Φ s y) (Y (Φ t y)) t :=
      hasDerivAt_iff_hasFDerivAt.mpr
        (((hf y t ht).hasMFDerivAt (isOpen_Ioo.mem_nhds ht)).hasFDerivAt)
    exact hp.prodMk (hasDerivAt_spatial_flow hY hδ h₀ hf hφ hj y t ht)
  have hc : ContinuousAt (Function.uncurry F) (0,x) :=
    hj.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨⟨neg_lt_zero.mpr hδ,hδ⟩,mem_univ _⟩)
  have hv : ContinuousAt (Function.uncurry V) (0,x) :=
    (hY.continuous.continuousAt.comp hc.fst).prodMk
      (((hY.continuous_fderiv one_ne_zero).continuousAt.comp hc.fst).clm_comp hc.snd)
  unfold ncSecant
  simpa only [F, V, h₀, id_eq, fderiv_id, ContinuousLinearMap.comp_id] using
    nc_parameter_limit hδ hv hd

end RemovableSingularityLean.LocalGeometry
