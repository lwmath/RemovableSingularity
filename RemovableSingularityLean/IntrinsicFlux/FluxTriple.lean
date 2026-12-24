/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.IntrinsicFlux.FluxTripleLinear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Isolation of a triple point

§5. Adjoin a defining function of the surface to two time
differences. Injectivity of its differential isolates the simultaneous
zero, without any higher regularity hypothesis.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

open Filter Topology
open scoped RealInnerProductSpace ContDiff
local notation "Q" => ℝ × ℝ

local notation "D" => fderiv ℝ
local notation "G" => gapBaseGradient

theorem flux_triple {S : Set E3} {x : E3} {u v w : E3 → ℝ}
    (hs : embedded_surface S) (hx : x ∈ S)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x)
    (hu' : ‖G S u x‖ = 1) (hv' : ‖G S v x‖ = 1) (hw' : ‖G S w x‖ = 1)
    (huv : G S u x ≠ G S v x) (huw : G S u x ≠ G S w x) (hvw : G S v x ≠ G S w x)
    (he : u x = v x) (he' : u x = w x) :
    ∀ᶠ y in 𝓝[S] x, u y = v y → u y = w y → y = x := by
  obtain ⟨g,hg⟩ := hs x hx
  obtain ⟨_,hn,_,ho⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have hc : ContDiffAt ℝ 2 g x := hg.1.contDiffAt
  have ht {f : E3 → ℝ} (hd : DifferentiableAt ℝ f x) :
      ⟪gapLocalNormal g x,G S f x⟫ = 0 := by
    rw [higher_gradient_local hs hx hg hd,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hn,one_pow,mul_one,sub_self]
  let L := (D g x).prod (((D u x) - D v x).prod (D u x - D w x))
  have hz (z : E3) (hz : L z = 0) : z = 0 := by
    have hg' := (ho z).mp (congrArg Prod.fst hz)
    have h {f : E3 → ℝ} (hd : DifferentiableAt ℝ f x) :
        ⟪G S u x - G S f x,z⟫ = D u x z - D f x z := by
      rw [higher_gradient_local hs hx hg hu,higher_gradient_local hs hx hg hd]
      simp only [inner_sub_left,real_inner_smul_left,hg',inner_gradient_left,mul_zero,sub_zero]
    apply flux_triple_linear hn hu' hv' hw' (ht hu) (ht hv) (ht hw) huv huw hvw hg'
    · rw [h hv]
      exact congrArg (fun t => t.2.1) hz
    · rw [h hw]
      exact congrArg (fun t => t.2.2) hz
  have hi : Function.Injective L :=
    fun a b hab => sub_eq_zero.mp (hz _ (by rw [map_sub,hab,sub_self]))
  obtain ⟨C,_,hC⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hi
  let f := fun y => (g y,u y - v y,u y - w y)
  have hf : HasFDerivAt f L x := (hc.differentiableAt (by decide)).hasFDerivAt.prodMk
    ((hu.hasFDerivAt.sub hv.hasFDerivAt).prodMk (hu.hasFDerivAt.sub hw.hasFDerivAt))
  have hh : ∀ᶠ y in 𝓝[≠] x, f y ≠ f x := hf.eventually_ne ⟨C,hC⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hg.2.2,
    nhdsWithin_le_nhds (eventually_nhdsWithin_iff.mp hh)] with y hy hgy hne h1 h2
  by_contra h
  apply hne h
  simp only [f,hgy.mp hy,hg.2.2.self_of_nhds.mp hx,sub_eq_zero.mpr he,
    sub_eq_zero.mpr he',sub_eq_zero.mpr h1,sub_eq_zero.mpr h2]

end RemovableSingularityLean.IntrinsicFlux
