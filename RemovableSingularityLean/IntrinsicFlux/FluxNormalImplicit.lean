/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Local height of a transverse normal intersection

§5. Extend the prescribed normal on the initial sheet
by the normalized gradient of a local equation. The defining equation
at the second point has nonzero derivative in the height variable.
The implicit function theorem then gives a local height on ambient space.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace

theorem flux_normal_implicit {S : Set E3} {p q : E3} {ν : E3 → E3} {t : ℝ}
    (hs : embedded_surface S) (hp : p ∈ S) (hq : q ∈ S) (he : p+t • ν p = q)
    (hνp : ContinuousWithinAt ν S p ∧ ∀ᶠ z in 𝓝[S] p, euclideanUnitNormal S z (ν z))
    (hνq : ContinuousWithinAt ν S q ∧ ∀ᶠ z in 𝓝[S] q, euclideanUnitNormal S z (ν z))
    (hn : ⟪ν q,ν p⟫ ≠ 0) :
    ∃ f : E3 → ℝ, ContDiffAt ℝ 1 f p ∧ f p = t ∧
      ∀ᶠ z in 𝓝[S] p, z + f z • ν z ∈ S := by
  obtain ⟨h,hh,hnp⟩ := flux_normal_chart hs hp hνp.1 hνp.2
  obtain ⟨g,hg,hnq⟩ := flux_normal_chart hs hq hνq.1 hνq.2
  let N := gapLocalNormal h
  let X := fun z : E3 × ℝ => z.1 + z.2 • N z.1
  let R := g ∘ X
  have hN : ContDiffAt ℝ 1 N p := (gap_local_normal_eventually hh).self_of_nhds.1
  have hX : ContDiffAt ℝ 1 X (p,t) :=
    contDiffAt_fst.add (contDiffAt_snd.smul (hN.comp (f := Prod.fst) (p,t) contDiffAt_fst))
  have he' : X (p,t) = q := by
    change p + t • gapLocalNormal h p = q
    rwa [← hnp.self_of_nhdsWithin hp]
  have hg' : ContDiffAt ℝ 1 g q := (show ContDiffAt ℝ 2 g q from hg.1.contDiffAt).of_le
    (by norm_num)
  have hR : ContDiffAt ℝ 1 R (p,t) :=
    ContDiffAt.comp (p,t) (show ContDiffAt ℝ 1 g (X (p,t)) by rwa [he']) hX
  have h₀ : R (p,t) = 0 := by
    rw [show R (p,t) = g q from congrArg g he']
    exact hg.2.2.self_of_nhds.mp hq
  have hd : fderiv ℝ g q (N p) ≠ 0 := by
    rw [hnq.self_of_nhdsWithin hq,hnp.self_of_nhdsWithin hp] at hn
    exact fun h => hn (((gap_local_normal_eventually hg).self_of_nhds.2.2.2 _).mp h)
  have hdX : HasDerivAt (fun u => X (p,u)) (N p) t := by
    simpa only [X,one_smul] using ((hasDerivAt_id' t).smul_const (N p)).const_add p
  have hdr : HasDerivAt (fun u => R (p,u)) (fderiv ℝ g q (N p)) t :=
    (hg'.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq t hdX he'.symm
  have hi : (fderiv ℝ R (p,t) ∘L ContinuousLinearMap.inr ℝ E3 ℝ).IsInvertible := by
    have hu : HasFDerivAt (fun u : ℝ => (p,u)) (ContinuousLinearMap.inr ℝ E3 ℝ) t :=
      (hasFDerivAt_const p t (𝕜 := ℝ)).prodMk (hasFDerivAt_id _)
    exact ⟨_,(hdr.hasFDerivAt_equiv hd).unique
      ((hR.differentiableAt one_ne_zero).hasFDerivAt.comp t hu)⟩
  let f := hR.implicitFunction one_ne_zero hi
  have hf : ContDiffAt ℝ 1 f p := hR.contDiffAt_implicitFunction one_ne_zero hi
  have hfp : f p = t := hR.implicitFunction_apply_self one_ne_zero hi
  refine ⟨f,hf,hfp,?_⟩
  have ht : Tendsto (fun z => X (z,f z)) (𝓝 p) (𝓝 q) := by
    have hpair : Tendsto (fun z => (z,f z)) (𝓝 p) (𝓝 (p,t)) := by
      rw [← hfp]
      exact continuousAt_id.prodMk hf.continuousAt
    rw [← he']
    exact hX.continuousAt.tendsto.comp hpair
  have hz : ∀ᶠ z in 𝓝 p, R (z,f z) = 0 :=
    (hR.eventually_apply_implicitFunction one_ne_zero hi).mono fun _ hz => hz.trans h₀
  filter_upwards [hnp,nhdsWithin_le_nhds hz,nhdsWithin_le_nhds (ht.eventually hg.2.2)]
    with z heq hzero hmem
  rw [heq]
  exact hmem.mpr hzero

end RemovableSingularityLean.IntrinsicFlux
