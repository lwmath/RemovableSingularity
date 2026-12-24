/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCellMeasure
import RemovableSingularityLean.IntrinsicFlux.FluxPolarCancel
import RemovableSingularityLean.IntrinsicFlux.FluxRegularJacobi
import RemovableSingularityLean.OneSidedCurvature.MassFlowJacobi
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# The angular density along a positive ray

§5. The angular speed equals the positive Jacobi factor on the
open ray. The scalar Jacobi equation gives C¹ regularity there even
though the flow itself is only C¹.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace

local notation "Q" => ℝ × ℝ

theorem flux_ray_density {S U : Set E3} {p a b : E3} {d δ H : ℝ} {A : Q → E3 × E3}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hpos : ‖p‖ < 1 / 4) (hδ : 0 < δ) (hd : 0 < d) (hd' : d ≤ 1 / 8)
    (hH : 0 ≤ H) (hsmall : H * (2*d)^2 ≤ 1 / 8)
    (hA : MassFlowOn S A (Ioo (-δ) (2*d))) (h0 : ∀ θ, A (0,θ) = (p,rayDirection a b θ))
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0)
    (hK : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ H) :
    ∀ θ : ℝ, ∀ t ∈ Ioo 0 (2*d),
      let j := fun r => fluxPolarDensity A (r,θ)
      ContDiffAt ℝ 1 j t ∧ 0 < j t ∧
        ∀ l : ℝ, fluxPolarError A l (t,θ) = deriv j t / j t - 1 / (l+t) := by
  obtain ⟨J,M,hJ,_⟩ :=
    flux_regular_jacobi hs hp ho hpos hδ hd hd' hH hsmall hA h0 ha hb hab hK
  intro θ t ht j
  have he (r) (hr : r ∈ Ioo 0 (2*d)) : j r = J (r,θ) := by
    obtain ⟨_,_,hg,_,hl⟩ := hJ θ r (Ioo_subset_Ico_self hr)
    rw [real_inner_self_eq_norm_sq] at hg
    exact (sq_eq_sq₀ (norm_nonneg _) ((half_pos hr.1).trans_le hl).le).mp hg
  obtain ⟨_,_,_,hj,hl⟩ := hJ θ t (Ioo_subset_Ico_self ht)
  have hposj := ((half_pos ht.1).trans_le hl).trans_eq (he t ht).symm
  refine ⟨?_,hposj,?_⟩
  · obtain ⟨K,N,hK'⟩ := hA.jacobi hδ (mul_pos zero_lt_two hd) hs hp ho h0 ha hb hab
    obtain ⟨_,_,_,hk⟩ := hK' θ
    let k := fun r => K (r,θ)
    have hc : ContDiffOn ℝ 1 k (Ioo 0 (2*d)) := by
      have hm : ContinuousOn (fun r => N (r,θ)) (Ioo 0 (2*d)) :=
        fun r hr => (hk r (Ioo_subset_Ico_self hr)).2.1.continuousAt.continuousWithinAt
      refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioo).mpr
        ⟨fun r hr => (hk r (Ioo_subset_Ico_self hr)).1.differentiableAt.differentiableWithinAt,
          by simp,?_⟩
      exact contDiffOn_zero.mpr (hm.congr fun r hr => (hk r (Ioo_subset_Ico_self hr)).1.deriv)
    have he' (r) (hr : r ∈ Ioo 0 (2*d)) : j r = |k r| := by
      have hg := (hk r (Ioo_subset_Ico_self hr)).2.2.2.2
      rw [real_inner_self_eq_norm_sq] at hg
      exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (hg.trans (sq_abs _).symm)
    have hn : k t ≠ 0 := abs_pos.mp (hposj.trans_eq (he' t ht))
    exact ((hc.contDiffAt (isOpen_Ioo.mem_nhds ht)).abs hn).congr_of_eventuallyEq
      ((isOpen_Ioo.eventually_mem ht).mono he')
  intro l
  have hdj : HasDerivAt j (M (t,θ)) t :=
    hj.congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem ht).mono he)
  rw [hdj.deriv,he t ht]
  exact flux_polar_rate (j := fun r => J (r,θ)) (m := fun r => M (r,θ))
    hs hp ho hδ hA ht (hJ θ) l

end RemovableSingularityLean.IntrinsicFlux
