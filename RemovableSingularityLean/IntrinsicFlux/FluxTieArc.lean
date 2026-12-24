/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxConormal
import RemovableSingularityLean.FiniteGenus.RimArcs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The regular tie arc of two branches

§5. The conormal gives a tangent direction on which the branch
difference has nonzero derivative. Complete the surface equation and
the difference to local coordinates, as for a transverse rim arc.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry FiniteGenus
open scoped ContDiff RealInnerProductSpace

theorem flux_tie_arc {S : Set E3} {x : E3} {u v : E3 → ℝ}
    (hs : embedded_surface S) (hx : x ∈ S) (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (he : u x = v x) (hne : gapBaseGradient S u x ≠ gapBaseGradient S v x) :
    ∃ γ : ℝ → E3, γ 0 = x ∧ ContDiffAt ℝ 2 γ 0 ∧ deriv γ 0 ≠ 0 ∧
      (∀ᶠ t in 𝓝 0, γ t ∈ S ∧ u (γ t) = v (γ t)) ∧
      ∃ z : E3 → ℝ, Continuous z ∧ z x = 0 ∧ (∀ᶠ t in 𝓝 0, z (γ t) = t) ∧
        ∀ᶠ y in 𝓝[S] x, u y = v y → γ (z y) = y := by
  obtain ⟨g,hg⟩ := hs x hx
  obtain ⟨hd,hg'⟩ := strict_surface_equation hg
  obtain ⟨_,hn,_,ho⟩ := (gap_local_normal_eventually hg).self_of_nhds
  obtain ⟨ht,_,hp,_⟩ := flux_conormal_tie hs hx (hu.differentiableAt (by decide))
    (hv.differentiableAt (by decide)) he hne
  rw [gap_tangentConeAt_eq hx hg hn (fun z => (ho z).mp),SetLike.mem_coe,
    Submodule.mem_orthogonal_singleton_iff_inner_right] at ht
  let L := (fderiv ℝ g x).prod (fderiv ℝ (u - v) x)
  have hL : Function.Surjective L := transverse_coordinates hg' ((ho _).mpr ht)
    (hp.trans_ne (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
  obtain ⟨Q,hQ⟩ := complete_differential (B := ℝ) hL (by simp [E3,Module.finrank_prod])
  let z := fun y => Q (y - x)
  let F : E3 → (ℝ × ℝ) × ℝ := fun y => ((g y,(u - v) y),z y)
  let A := (LinearEquiv.ofBijective (L.prod Q).toLinearMap hQ).toContinuousLinearEquiv
  have hc : ContDiffAt ℝ 2 g x := hg.1.contDiffAt
  have hz : ContDiff ℝ 2 z := Q.contDiff.comp (contDiff_id.sub contDiff_const)
  have hF : ContDiffAt ℝ 2 F x := (hc.prodMk (hu.sub hv)).prodMk hz.contDiffAt
  have hA : HasFDerivAt F (A : E3 →L[ℝ] (ℝ × ℝ) × ℝ) x :=
    (hd.hasFDerivAt.prodMk ((hu.sub hv).differentiableAt (by decide)).hasFDerivAt).prodMk
      (Q.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x))
  have h₂ : (2 : WithTop ℕ∞) ≠ 0 := by decide
  have hstrict := hF.hasStrictFDerivAt hA h₂
  let G := hF.localInverse hA h₂
  let γ : ℝ → E3 := fun t => G ((0,0),t)
  have hzx : z x = 0 := by simp [z]
  have h₀ : F x = ((0,0),(0 : ℝ)) :=
    Prod.ext (Prod.ext (hg.2.2.self_of_nhds.mp hx) (sub_eq_zero.mpr he)) hzx
  have hG : ContDiffAt ℝ 2 G ((0,0),0) := h₀ ▸ hF.to_localInverse hA h₂
  have hγ : ContDiffAt ℝ 2 γ 0 :=
    hG.comp 0 (f := Prod.mk (0,0)) (contDiffAt_const.prodMk contDiffAt_id)
  have hγx : γ 0 = x := by
    unfold γ
    rw [← h₀]
    exact hF.localInverse_apply_image hA h₂
  have hright : ∀ᶠ w in 𝓝 ((0,0),(0 : ℝ)), F (G w) = w :=
    h₀ ▸ hstrict.eventually_right_inverse
  have hmem : ∀ᶠ t in 𝓝 0, γ t ∈ S ∧ u (γ t) = v (γ t) ∧ z (γ t) = t := by
    have hm := hγ.continuousAt.tendsto
    rw [hγx] at hm
    filter_upwards [hm.eventually hg.2.2,
      (continuous_const.prodMk continuous_id |>.tendsto (0 : ℝ)).eventually hright] with t ht ht'
    exact ⟨ht.mpr (congrArg Prod.fst (congrArg Prod.fst ht')),
      sub_eq_zero.mp (congrArg Prod.snd (congrArg Prod.fst ht')),congrArg Prod.snd ht'⟩
  have hzγ : ∀ᶠ t in 𝓝 0, z (γ t) = t := hmem.mono fun _ h => h.2.2
  refine ⟨γ,hγx,hγ,rim_arc_regular (Q := Q) (x := x) (hγ.differentiableAt (by decide)) hzγ,
    hmem.mono fun _ h => ⟨h.1,h.2.1⟩,z,hz.continuous,hzx,hzγ,?_⟩
  filter_upwards [self_mem_nhdsWithin,hg.2.2.filter_mono nhdsWithin_le_nhds,
    hstrict.eventually_left_inverse.filter_mono nhdsWithin_le_nhds] with y hy hy' hinv htie
  change G ((g y,u y - v y),z y) = y at hinv
  rw [hy'.mp hy,sub_eq_zero.mpr htie] at hinv
  exact hinv

end RemovableSingularityLean.IntrinsicFlux
