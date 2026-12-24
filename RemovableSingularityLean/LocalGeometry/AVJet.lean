/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVRegular
public import RemovableSingularityLean.RemovalCriteria.CofactorVariation
import RemovableSingularityLean.RemovalCriteria.FlowRegularity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.NormNum

/-!
# Time derivatives of the Euclidean flow and its spatial differential

§2. The variational equation gives joint continuity of
the time derivative of the first jet for a compactly supported C¹ field.
The initial point and normal can vary continuously with a parameter.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology RemovalCriteria
open scoped Manifold

local notation "I₃" => 𝓘(ℝ, E3)
local notation "J" => Ioo (-1 : ℝ) 1
local notation "End₃" => E3 →L[ℝ] E3

variable {Y : E3 → E3} {Ψ : ℝ → E3 → E3}

private theorem av_jet_data (hY : ContDiff ℝ 1 Y) (hk : HasCompactSupport Y)
    (h₀ : Ψ 0 = id) (hf : ∀ y, IsMIntegralCurveOn (I := I₃) (fun t => Ψ t y) Y J) :
    (∀ u : ℝ × E3, u.1 ∈ J →
      ContinuousAt (fun p : ℝ × E3 => (Ψ p.1 p.2, fderiv ℝ (Ψ p.1) p.2)) u) ∧
    ∀ t ∈ J, ∀ y, HasDerivAt (fun s => Ψ s y) (Y (Ψ t y)) t ∧
      HasDerivAt (fun s => fderiv ℝ (Ψ s) y)
        ((fderiv ℝ Y (Ψ t y)).comp (fderiv ℝ (Ψ t) y)) t := by
  have hc := euclideanFlowRegularity_of_contDiff hY hk 1 Ψ zero_lt_one h₀ hf
  have ha (p : ℝ × E3) (hp : p.1 ∈ J) : ContDiffAt ℝ 1 (Function.uncurry Ψ) p :=
    hc.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩)
  have hφ (t) (ht : t ∈ J) : ContDiff ℝ 1 (Ψ t) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      (ha (t,x) ht).comp (f := fun z => (t,z)) x
        (contDiffAt_const.prodMk contDiffAt_id)
  have hj (p : ℝ × E3) (hp : p.1 ∈ J) :
      ContinuousAt (fun u : ℝ × E3 => (Ψ u.1 u.2, fderiv ℝ (Ψ u.1) u.2)) p := by
    have hg : ContDiffAt ℝ 1 (Function.uncurry fun q : ℝ × E3 => Ψ q.1) (p,p.2) :=
      (ha p hp).comp (f := fun q : (ℝ × E3) × E3 => (q.1.1,q.2)) (p,p.2)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact (ha p hp).continuousAt.prodMk
      (hg.fderiv (m := 0) contDiffAt_snd (by norm_num)).continuousAt
  refine ⟨hj, fun t ht y => ⟨?_, ?_⟩⟩
  · exact hasDerivAt_iff_hasFDerivAt.mpr
      (((hf y t ht).hasMFDerivAt (isOpen_Ioo.mem_nhds ht)).hasFDerivAt)
  · exact hasDerivAt_spatial_flow hY zero_lt_one h₀ hf hφ
      (fun p hp => (hj p hp.1).continuousWithinAt) y t ht

/-- At time zero the first jet has derivative given by the field and
its spatial differential, and the spatial determinant is locally positive. -/
theorem av_jet (hY : ContDiff ℝ 1 Y) (hk : HasCompactSupport Y)
    (h₀ : Ψ 0 = id) (hf : ∀ y, IsMIntegralCurveOn (I := I₃) (fun t => Ψ t y) Y J) :
    (∀ u : ℝ × E3, u.1 ∈ J →
      ContinuousAt (fun p : ℝ × E3 => (Ψ p.1 p.2, fderiv ℝ (Ψ p.1) p.2)) u) ∧
    ∀ y, HasDerivAt (fun t => Ψ t y) (Y y) 0 ∧
      HasDerivAt (fun t => fderiv ℝ (Ψ t) y) (fderiv ℝ Y y) 0 ∧
      ∀ᶠ u : ℝ × E3 in 𝓝 (0,y), 0 < (spatialMatrix (fderiv ℝ (Ψ u.1) u.2)).det := by
  obtain ⟨hj,hd⟩ := av_jet_data hY hk h₀ hf
  have ht : (0 : ℝ) ∈ J := ⟨neg_lt_zero.mpr zero_lt_one,zero_lt_one⟩
  refine ⟨hj, fun y => ?_⟩
  have hy := hd 0 ht y
  rw [h₀, id_eq, fderiv_id, ContinuousLinearMap.comp_id] at hy
  refine ⟨hy.1, hy.2, ?_⟩
  have hdet : Continuous (fun A : End₃ => (spatialMatrix A).det) := by
    have hm (i j : Fin 3) : Continuous (fun A : End₃ => spatialMatrix A i j) :=
      continuous_const.inner (continuous_id.clm_apply continuous_const)
    simp only [Matrix.det_fin_three]
    fun_prop
  have hp : 0 < (spatialMatrix (fderiv ℝ (Ψ 0) y)).det := by
    rw [h₀, fderiv_id, spatialMatrix_id, Matrix.det_one]
    exact zero_lt_one
  exact (hdet.continuousAt.comp (hj (0,y) ht).snd).eventually (lt_mem_nhds hp)

/-- Joint continuity, with a continuous time derivative, after evaluating
a C¹ function on the initial data and the first jet of the flow. -/
theorem av_jet_regular (hY : ContDiff ℝ 1 Y) (hk : HasCompactSupport Y)
    (h₀ : Ψ 0 = id) (hf : ∀ y, IsMIntegralCurveOn (I := I₃) (fun t => Ψ t y) Y J)
    {P : Type*} [TopologicalSpace P] {x z : P → E3} {p : P}
    (hx : ∀ᶠ q in 𝓝 p, ContinuousAt x q ∧ ContinuousAt z q)
    {H : (E3 × E3) × (E3 × End₃) → ℝ}
    (hH : ContDiffAt ℝ 1 H ((x p,z p),x p,ContinuousLinearMap.id ℝ E3)) :
    ∀ᶠ u in 𝓝 (0,p), avRegular (fun t q => H ((x q,z q),Ψ t (x q),fderiv ℝ (Ψ t) (x q))) u := by
  obtain ⟨hj,hd⟩ := av_jet_data hY hk h₀ hf
  let Z (u : ℝ × P) := ((x u.2,z u.2),Ψ u.1 (x u.2),fderiv ℝ (Ψ u.1) (x u.2))
  let V (u : ℝ × P) := ((0 : E3 × E3),Y (Ψ u.1 (x u.2)),
    (fderiv ℝ Y (Ψ u.1 (x u.2))).comp (fderiv ℝ (Ψ u.1) (x u.2)))
  have hh : ContDiffAt ℝ 1 H (Z (0,p)) := by
    simpa only [Z,h₀,id_eq,fderiv_id] using hH
  apply av_regular_comp (Z := Z) (V := V) hh
  have ht : (0 : ℝ) ∈ J := ⟨neg_lt_zero.mpr zero_lt_one,zero_lt_one⟩
  filter_upwards [continuousAt_fst.eventually (isOpen_Ioo.eventually_mem ht),
    continuousAt_snd.eventually hx] with u hu hx'
  have hc : ContinuousAt (fun v : ℝ × P =>
      (Ψ v.1 (x v.2),fderiv ℝ (Ψ v.1) (x v.2))) u :=
    (hj (u.1,x u.2) hu).comp (f := fun v : ℝ × P => (v.1,x v.2))
      (continuousAt_fst.prodMk (hx'.1.comp continuousAt_snd))
  have hd' := hd u.1 hu (x u.2)
  exact ⟨((hx'.1.prodMk hx'.2).comp continuousAt_snd).prodMk hc,
    continuousAt_const.prodMk ((hY.continuous.continuousAt.comp hc.fst).prodMk
      (((hY.continuous_fderiv one_ne_zero).continuousAt.comp hc.fst).clm_comp hc.snd)),
    (hasDerivAt_const u.1 (x u.2,z u.2)).prodMk (hd'.1.prodMk hd'.2)⟩

end RemovableSingularityLean.LocalGeometry
