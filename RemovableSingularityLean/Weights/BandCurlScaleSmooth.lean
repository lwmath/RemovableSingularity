/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlScaleMeasure
public import RemovableSingularityLean.OneSidedCurvature.HigherMoll
public import RemovableSingularityLean.LocalGeometry.NHWeakRuleBase
import RemovableSingularityLean.LocalGeometry.JOWeakTest
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.NormNum

/-!
# Approximation on one physical graph

§7. Extend smooth planar approximants by the affine
projection. The ambient gradients converge in surface L² on the
smaller disk. Their tangent projections can be taken after adding
the labels.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry OneSidedCurvature InnerProductSpace MeasureTheory Topology
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {r R : ℝ}
local notation "U" => ball (0:Plane) r
local notation "K" => closedBall (0:Plane) r
local notation "μ" => volume.restrict U

private theorem band_curl_scale_affine {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    (Q : E3 →L[ℝ] Plane) (x z : E3) :
    gradient (fun y => u (Q (y - x))) z =
      ∑ i, D u (Q (z - x)) (b i) • Q.adjoint (b i) := by
  have hq : HasFDerivAt (fun y => Q (y - x)) Q z := by
    exact Q.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)
  have he := ((hu.differentiable (by simp) _).hasFDerivAt.comp z hq).fderiv
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, show D (fun y => u (Q (y - x))) z = _ from he,
    ContinuousLinearMap.comp_apply, sum_inner]
  conv_lhs => rw [← (b).sum_repr' (Q v),map_sum]
  simp only [map_smul,smul_eq_mul,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left,
    mul_comm]

theorem band_curl_scale_smooth {X : Plane → E3} {Q : E3 →L[ℝ] Plane} {x : E3}
    (hr : 0 < r) (hrR : r < R) (hc : ∀ y ∈ ball 0 R, ContDiffAt ℝ 2 X y)
    (hq : ∀ y ∈ ball 0 R, Q (X y - x) = y) {f : E3 → ℝ}
    (hw : ∀ i, ∃ g : Plane → ℝ, nhWeakDisk R 4 (b i) (fun y => f (X y)) g) :
    let ν := (surfaceMeasure E3).restrict (X '' U)
    ∃ (ψ : ℕ → E3 → ℝ) (L : E3 → E3), (∀ n, ContDiff ℝ ∞ (ψ n)) ∧
      TendstoUniformlyOn ψ f atTop (X '' U) ∧ MemLp L 2 ν ∧
      Tendsto (fun n => eLpNorm (gradient (ψ n) - L) 2 ν) atTop (𝓝 0) := by
  intro ν
  choose g hg using hw
  obtain ⟨u,hu,hlim,hd⟩ := exists_weak_smooth_approximation (f := fun y => f (X y))
    (g := g) hr hrR ((hg 0).1.mono ball_subset_closedBall)
    (fun i => (hg i).2.1) (fun i ψ hψ hs ht => by
      simpa only [mul_comm] using (hg i).2.2 ψ hψ hs ht)
  let ψ := fun n z => u n (Q (z - x))
  let L := fun z => ∑ i, g i (Q (z - x)) • Q.adjoint (b i)
  refine ⟨ψ,L,fun n => (hu n).comp (Q.contDiff.comp (contDiff_id.sub contDiff_const)),?_,?_⟩
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim ε hε] with n hn
    rintro _ ⟨y,hy,rfl⟩
    rw [show ψ n (X y) = u n y by simp only [ψ,hq y (ball_subset_ball hrR.le hy)]]
    exact hn y (ball_subset_closedBall hy)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let V := fun i (_ : Plane) => Q.adjoint (b i)
  have hv (i) : MemLp (V i) ∞ μ := jo_disk_memLp continuousOn_const ∞
  have hg' (i) : MemLp (g i) 2 μ :=
    ((hg i).2.1.mono_measure (Measure.restrict_mono_set _
      (ball_subset_ball hrR.le))).mono_exponent (by norm_num)
  constructor
  · apply (higher_memLp_two_image_iff hrR hc hq _).mpr
    refine MemLp.ae_eq ?_ (((hg' 0).smul (hv 0)).add ((hg' 1).smul (hv 1)))
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    simp only [Function.comp_apply,L,Fin.sum_univ_two,hq y (ball_subset_ball hrR.le hy),
      Pi.add_apply,V]
    rfl
  let d := fun n i y => D (u n) y (b i) - g i y
  have hdu (n) (i) : MemLp (d n i) 2 μ := by
    have h : MemLp (fun y => D (u n) y (b i)) 2 μ :=
      jo_disk_memLp (((hu n).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn 2
    exact h.sub (hg' i)
  let G := fun n => gradient (ψ n) - L
  have he (n) : G n ∘ X =ᵐ[μ] d n 0 • V 0 + d n 1 • V 1 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    change gradient (ψ n) (X y) - L (X y) = d n 0 y • V 0 y + d n 1 y • V 1 y
    unfold ψ
    rw [band_curl_scale_affine (hu n) Q x (X y)]
    unfold L
    rw [hq y (ball_subset_ball hrR.le hy),← Finset.sum_sub_distrib,Fin.sum_univ_two,
      ← sub_smul,← sub_smul]
  refine (band_curl_scale_image_limit (G := G) hrR hc hq
    (fun n => MemLp.ae_eq (he n).symm (((hdu n 0).smul (hv 0)).add
      ((hdu n 1).smul (hv 1)))) ?_).2
  have hs (i) := ENNReal.Tendsto.mul_const (hd i).2 (Or.inr (hv i).eLpNorm_ne_top)
  have hl := (hs 0).add (hs 1)
  rw [zero_mul,zero_mul,zero_add] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le) ?_
  intro n
  exact (eLpNorm_congr_ae (p := 2) (he n)).le.trans
    ((eLpNorm_add_le (by norm_num)).trans (add_le_add
      (eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top 2 (hv 0).aestronglyMeasurable)
      (eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top 2 (hv 1).aestronglyMeasurable)))

end RemovableSingularityLean.Weights
