/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArcVariation
public import RemovableSingularityLean.IntrinsicFlux.FluxGradient
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Variation of a Lipschitz test along a unit speed surface arc

§5. The arc velocity lies in the tangent plane.
Pairing the tangential gradient with this velocity gives the
derivative of the restricted test almost everywhere.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open scoped ENNReal RealInnerProductSpace

theorem flux_arc_test {S : Set E3} {f : E3 → ℝ} {γ : ℝ → E3} {l : ℝ}
    (hs : embedded_surface S) (_hl : 0 < l) (hf : ∃ M, LipschitzOnWith M f S)
    (hg : ∀ t ∈ Icc 0 l, γ t ∈ S) (hlip : LipschitzOnWith 1 γ (Icc 0 l))
    (hd : ∀ t ∈ Ioo 0 l, ∃ v, HasDerivAt γ v t ∧ ‖v‖ = 1)
    (ha : ∀ᵐ t : ℝ, t ∈ Ioo 0 l → DifferentiableWithinAt ℝ f S (γ t))
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ l) :
    ENNReal.ofReal |f (γ v) - f (γ u)| ≤
      ∫⁻ t in Ioc u v, ENNReal.ofReal ‖gapBaseGradient S f (γ t)‖ := by
  obtain ⟨M,hM⟩ := hf
  have hcomp := hM.comp hlip (fun {t} ht => hg t ht)
  refine flux_arc_variation huv (hcomp.mono (Icc_subset_Icc hu hv)) ?_
  filter_upwards [ha] with t ha'
  intro ht
  have ht' : t ∈ Ioo 0 l := Ioo_subset_Ioo hu hv ht
  obtain ⟨w,hw,hnw⟩ := hd t ht'
  have hm : ∀ᶠ z in 𝓝 t, γ z ∈ S :=
    (isOpen_Ioo.eventually_mem ht').mono fun z hz => hg z (Ioo_subset_Icc_self hz)
  have he := (ha' ht').hasFDerivWithinAt.comp_hasDerivAt t hw hm
  have hx := hm.self_of_nhds
  have hw' : w ∈ tangentConeAt ℝ S (γ t) := flux_tangent hs ⟨γ,t,rfl,hw,hm⟩
  obtain ⟨g,hg',hN⟩ := exists_tangent_equation hs hx
  obtain ⟨_,hn,_,ho⟩ := (gap_local_normal_eventually hg').self_of_nhds
  rw [gap_tangentConeAt_eq hx hg' hn (fun z => (ho z).mp),SetLike.mem_coe,
    Submodule.mem_orthogonal_singleton_iff_inner_right] at hw'
  have hid : ⟪gapBaseGradient S f (γ t),w⟫ = deriv (f ∘ γ) t := by
    rw [gapBaseGradient,gapTangentialGradient,hN,
      NormedSpace.normalize_eq_self_of_norm_eq_one hn,inner_sub_left,real_inner_smul_left,
      hw',mul_zero,sub_zero,inner_gradientWithin_left,he.deriv]
  rw [← hid]
  exact ENNReal.ofReal_le_ofReal ((abs_real_inner_le_norm _ _).trans (by rw [hnw,mul_one]))

end RemovableSingularityLean.IntrinsicFlux
