/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Variation
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import RemovableSingularityLean.Foundations.Density
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Isolating a regular parametrized patch

§2 of `gaplemma`. The defining equation of a stationary sheet
and the inverse function theorem give an ambient window in which the sheet
lies entirely in a prescribed parameter patch.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology Manifold

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {x : Plane} {U : Set Plane} {f : Plane → Space}

/-- If the vertical derivative is the identity, the known zero at height
zero is locally the only one over each nearby parameter. -/
private theorem eventually_zero_snd {H : Plane × ℝ → ℝ} {D : Plane × ℝ →L[ℝ] ℝ}
    (hd : HasStrictFDerivAt H D (x, 0)) (hD : ∀ t, D (0, t) = t)
    (h0 : ∀ᶠ y in 𝓝 x, H (y, 0) = 0) :
    ∀ᶠ p in 𝓝 (x, (0 : ℝ)), H p = 0 → p.2 = 0 := by
  have hi : (D.comp (ContinuousLinearMap.inr ℝ Plane ℝ)).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ ℝ, ContinuousLinearMap.ext fun t => (hD t).symm⟩
  have he := hd.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi
  have ht : Tendsto (fun p : Plane × ℝ => (p.1, (0 : ℝ))) (𝓝 (x, 0)) (𝓝 (x, 0)) :=
    continuousAt_fst.prodMk continuousAt_const
  have hp : Tendsto Prod.fst (𝓝 (x, (0 : ℝ))) (𝓝 x) := continuousAt_fst
  filter_upwards [he, ht.eventually he, hp.eventually h0] with p h₁ h₂ h₃
  intro h
  have hx := h0.self_of_nhds
  exact (h₁.mp (h.trans hx.symm)).symm.trans (h₂.mp (h₃.trans hx.symm))

/-- Add a transverse line to the parametrization. The resulting map covers
a neighborhood and the defining equation selects exactly its zero slice. -/
private theorem eventually_mem_gap_image {g : Space → ℝ} {L : Plane →L[ℝ] Space}
    {M : Space →L[ℝ] ℝ}
    (hf : HasStrictFDerivAt f L x) (hi : Function.Injective L)
    (hg : HasStrictFDerivAt g M (f x)) (hM : M ≠ 0)
    (h0 : ∀ᶠ y in 𝓝 x, g (f y) = 0) (hU : U ∈ 𝓝 x) :
    ∀ᶠ z in 𝓝 (f x), g z = 0 → z ∈ f '' U := by
  obtain ⟨v, hv⟩ := LinearMap.surjective (f := M.toLinearMap)
    (fun h => hM (ContinuousLinearMap.coe_injective h)) 1
  change M v = 1 at hv
  have hML : M.comp L = 0 := by
    have hc : (fun y => g (f y)) =ᶠ[𝓝 x] Function.const Plane 0 := h0
    have he := hc.fderiv_eq (𝕜 := ℝ)
    rw [(hg.comp x hf).hasFDerivAt.fderiv, fderiv_const] at he
    exact he
  let F := fun p : Plane × ℝ => f p.1 + p.2 • v
  let D := L.comp (ContinuousLinearMap.fst ℝ Plane ℝ) +
    (ContinuousLinearMap.snd ℝ Plane ℝ).smulRight v
  have hF : HasStrictFDerivAt F D (x, 0) :=
    (hf.comp (x, 0) hasStrictFDerivAt_fst).fun_add (hasStrictFDerivAt_snd.smul_const v)
  have hMD (p : Plane × ℝ) : M (D p) = p.2 := by
    change M (L p.1 + p.2 • v) = _
    have hz : M (L p.1) = 0 := DFunLike.congr_fun hML p.1
    rw [map_add, hz, map_smul, hv, smul_eq_mul, mul_one, zero_add]
  have hinj : Function.Injective D.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨y, t⟩ h
    change D (y, t) = 0 at h
    have ht : t = 0 := (hMD (y, t)).symm.trans ((congrArg M h).trans (map_zero M))
    change L y + t • v = 0 at h
    rw [ht, zero_smul, add_zero] at h
    exact Prod.ext (hi (h.trans (map_zero L).symm)) ht
  have hdim : Module.finrank ℝ (Plane × ℝ) = Module.finrank ℝ Space := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
      finrank_euclideanSpace_fin]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  have hmap := hF.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsurj)
  have hF0 (y : Plane) : F (y, 0) = f y := by
    simp only [F, zero_smul, add_zero]
  have hg' : HasStrictFDerivAt g M (F (x, 0)) := (hF0 x).symm ▸ hg
  have hz := eventually_zero_snd (hg'.comp (x, 0) hF) (fun t => hMD (0, t))
    (h0.mono fun y hy => by rw [hF0, hy])
  have hp : Tendsto Prod.fst (𝓝 (x, (0 : ℝ))) (𝓝 x) := continuousAt_fst
  rw [hF0] at hmap
  rw [← hmap, eventually_map]
  filter_upwards [hz, hp.eventually (eventually_mem_set.mpr hU)] with p h hpU
  intro he
  exact ⟨p.1, hpU, (hF0 p.1).symm.trans (congrArg F (Prod.ext rfl (h he).symm))⟩

/-- A regular parametrization into a stationary sheet covers the whole sheet
in a sufficiently small, relatively compact ambient window. -/
theorem exists_gap_isolation {G : Space × Space → ℝ} {S Ω : Set Space}
    (hstat : stationary (fun y v => G (y, v)) S Ω) (hxΩ : Ω ∈ 𝓝 (f x))
    (hf : ContDiffAt ℝ 1 f x) (hinj : Function.Injective (fderiv ℝ f x))
    (hmem : ∀ᶠ y in 𝓝 x, f y ∈ S) (hU : U ∈ 𝓝 x) :
    ∃ V : Set Space, IsOpen V ∧ f x ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ Ω ∧
      S ∩ V ⊆ f '' U := by
  obtain ⟨W, hw, hxw, hwΩ, hc⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton isOpen_interior
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hxΩ))
  have hxW := singleton_subset_iff.mp hxw
  obtain ⟨_, _, _, _, hd, _⟩ :=
    variation_test.exists_has_energy hstat hw hc (hwΩ.trans interior_subset)
  obtain ⟨_, g, _, hg, _⟩ := hd (f x) ⟨hmem.self_of_nhds, hxW⟩
  have hg' : ContDiffAt ℝ 1 g (f x) := by
    simpa only [Nat.cast_one] using contMDiffAt_iff_contDiffAt.mp hg.1
  have hM : fderiv ℝ g (f x) ≠ 0 := by
    intro h
    apply hg.2.1
    rw [mfderiv_eq_fderiv, h, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  have h0 : ∀ᶠ y in 𝓝 x, g (f y) = 0 := by
    filter_upwards [hmem, hf.continuousAt.eventually hg.2.2] with y hy he
    exact he.mp hy
  have him := eventually_mem_gap_image (hf.hasStrictFDerivAt_fderiv one_ne_zero) hinj
    (hg'.hasStrictFDerivAt_fderiv one_ne_zero) hM h0 hU
  obtain ⟨V, hV, hv, hxv⟩ := eventually_nhds_iff.mp (hg.2.2.and him)
  have hsub : closure (V ∩ W) ⊆ closure W := closure_mono inter_subset_right
  refine ⟨V ∩ W, hv.inter hw, ⟨hxv, hxW⟩, hc.of_isClosed_subset isClosed_closure hsub,
    hsub.trans (hwΩ.trans interior_subset), ?_⟩
  intro y hy
  obtain ⟨he, h⟩ := hV y hy.2.1
  exact h (he.mp hy.1)

end RemovableSingularityLean.LocalGeometry
