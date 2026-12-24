/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.FlowExistence
public import RemovableSingularityLean.LocalGeometry.FlowSpatialLimit
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Joint regularity in time and initial data

§2. Uniform approximation constructs the solution on a closed
time interval. On its interior the time derivative comes from the ODE
and the spatial derivative is the limit of the spatial differentials.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : E → E} {K U : Set E} {T : ℝ} {D : ℝ → E → E →L[ℝ] E}

/-- Continuous time and space partials give a jointly C¹ flow. -/
theorem contDiffOn_flow_of_spatial_derivative {Ψ : ℝ → E → E}
    (hU : IsOpen U) (hV : ContinuousOn V K)
    (hz : ∀ x ∈ U, IsIntegralCurveOn (fun s => Ψ s x) (fun _ => V) (Icc (-T) T))
    (hk : ∀ x ∈ U, MapsTo (fun s => Ψ s x) (Icc (-T) T) K)
    (hc : ContinuousOn (Function.uncurry Ψ) (Ioo (-T) T ×ˢ U))
    (hx : ∀ t ∈ Ioo (-T) T, ∀ x ∈ U, HasFDerivAt (Ψ t) (D t x) x)
    (hD : ContinuousOn (Function.uncurry D) (Ioo (-T) T ×ˢ U)) :
    ContDiffOn ℝ 1 (Function.uncurry Ψ) (Ioo (-T) T ×ˢ U) := by
  let S := Ioo (-T) T ×ˢ U
  have hs : IsOpen S := isOpen_Ioo.prod hU
  let L := fun t x => ContinuousLinearMap.toSpanSingleton ℝ (V (Ψ t x))
  have hspan : Continuous (fun v : E => (1 : ℝ →L[ℝ] ℝ).smulRight v) :=
    (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := ℝ) (F := E)).continuous_right
  have hL : ContinuousOn (Function.uncurry L) S :=
    hspan.comp_continuousOn (hV.comp hc (fun p hp => hk _ hp.2 (Ioo_subset_Icc_self hp.1)))
  have ht (p : ℝ × E) (hp : p ∈ S) :
      HasFDerivAt (fun s => Ψ s p.2) (L p.1 p.2) p.1 :=
    ((hz _ hp.2 p.1 (Ioo_subset_Icc_self hp.1)).hasDerivAt
      (Icc_mem_nhds hp.1.1 hp.1.2)).hasFDerivAt
  let J := fun p : ℝ × E => (L p.1 p.2).coprod (D p.1 p.2)
  have hJ : ContinuousOn J S :=
    (ContinuousLinearMap.coprodEquivL (𝕜 := ℝ) (E := ℝ) (F := E) (G := E) ℝ).continuous.comp_continuousOn
      (hL.prodMk hD)
  refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0)
    hs.uniqueDiffOn).mpr ⟨by simp, J, contDiffOn_zero.mpr hJ, ?_⟩
  intro p hp
  have hu := hs.eventually_mem hp
  exact (hasStrictFDerivAt_uncurry_coprod (f := Ψ) (f₁ := L) (f₂ := D)
    (hu.mono ht) (hu.mono fun q hq => hx q.1 hq.1 q.2 hq.2)
    (hL.continuousAt (hs.mem_nhds hp)) (hD.continuousAt (hs.mem_nhds hp))).hasFDerivAt.hasFDerivWithinAt

variable {ι : Type*} {l : Filter ι} [l.NeBot]
  {W : ι → E → E} {Φ : ι → ℝ → E → E} {C : ℝ}

/-- Construct the limiting solution family and identify its spatial
differential. Neither existence nor uniqueness of the limiting ODE
is a premise. The open patch is contained in the compact control set. -/
theorem exists_contDiffOn_flow_of_uniform_approximation
    (hC : 0 ≤ C) (hT : 0 < T) (hK : IsCompact K) (hV : ContinuousOn V K)
    (hlim : TendstoUniformlyOn W V l K)
    (h0 : ∀ i, ∀ x ∈ K, Φ i 0 x = x)
    (hW : ∀ i, ∀ x ∈ K, HasDerivAt (fun r => Φ i r x) (W i x) 0)
    (hlaw : ∀ i, ∀ τ ∈ Icc (-T) T, ∀ x ∈ K,
      ∀ᶠ r in 𝓝 (0 : ℝ), Φ i (τ - r) (Φ i r x) = Φ i τ x)
    (hd : ∀ i, ∀ τ ∈ Icc (-T) T, ∀ x ∈ K,
      DifferentiableAt ℝ (Function.uncurry (Φ i)) (τ, x))
    (hb : ∀ i, ∀ τ ∈ Icc (-T) T, ∀ x ∈ K, ‖fderiv ℝ (Φ i τ) x‖ ≤ C)
    (hU : IsOpen U) (hsub : U ⊆ K)
    (hz : ∀ i, ∀ x ∈ U, IsIntegralCurveOn (fun s => Φ i s x) (fun _ => W i) (Icc (-T) T))
    (hk : ∀ i, ∀ x ∈ U, MapsTo (fun s => Φ i s x) (Icc (-T) T) K)
    (hs : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (Φ i)) (Ioo (-T) T ×ˢ U))
    (hD : TendstoUniformlyOn (fun i (p : ℝ × E) => fderiv ℝ (Φ i p.1) p.2)
      (Function.uncurry D) l (Icc (-T) T ×ˢ U)) :
    ∃ Ψ : ℝ → E → E, (∀ x ∈ U, Ψ 0 x = x) ∧
      (∀ x ∈ U, IsIntegralCurveOn (fun s => Ψ s x) (fun _ => V) (Icc (-T) T)) ∧
      (∀ x ∈ U, MapsTo (fun s => Ψ s x) (Icc (-T) T) K) ∧
      TendstoUniformlyOn (fun i => Function.uncurry (Φ i)) (Function.uncurry Ψ) l
        (Icc (-T) T ×ˢ U) ∧
      (∀ t ∈ Ioo (-T) T, ∀ x ∈ U, HasFDerivAt (Ψ t) (D t x) x) ∧
      ContDiffOn ℝ 1 (Function.uncurry Ψ) (Ioo (-T) T ×ˢ U) := by
  obtain ⟨Ψ, hinit, hsol, hstay, hconv⟩ :=
    exists_flow_of_uniform_field_approximation hC hT hK hV hlim h0 hW hlaw hd hb hsub hz hk
  let S := Ioo (-T) T ×ˢ U
  have ho : IsOpen S := isOpen_Ioo.prod hU
  have hinc : S ⊆ Icc (-T) T ×ˢ U := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have hc : ContinuousOn (Function.uncurry Ψ) S :=
    (hconv.mono hinc).continuousOn (Eventually.of_forall fun i => (hs i).continuousOn).frequently
  have hder (t : ℝ) (ht : t ∈ Ioo (-T) T) : ∀ x ∈ U, HasFDerivAt (Ψ t) (D t x) x := by
    have hdt : TendstoUniformlyOn (fun i => fderiv ℝ (Φ i t)) (D t) l U :=
      (hD.comp (fun x => (t, x))).mono (fun x hx => ⟨Ioo_subset_Icc_self ht, hx⟩)
    have hst (i : ι) : ContDiffOn ℝ 1 (Φ i t) U :=
      (hs i).comp (contDiffOn_const.prodMk contDiffOn_id) (fun x hx => ⟨ht, hx⟩)
    exact (flow_spatial_limit_of_uniform_fderiv hC hT.le hlim h0 hW hlaw hd hb hU
      (Ioo_subset_Icc_self ht) hinit hsol hstay hst hdt).2.1
  refine ⟨Ψ, hinit, hsol, hstay, hconv, hder,
    contDiffOn_flow_of_spatial_derivative hU hV hsol hstay hc hder ?_⟩
  apply (hD.mono hinc).continuousOn
  refine (Eventually.of_forall fun i => ?_).frequently
  have hcomp := ((hs i).continuousOn_fderiv_of_isOpen ho le_rfl).clm_comp
    (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℝ E))
  apply hcomp.congr
  intro p hp
  exact ((hd i _ (Ioo_subset_Icc_self hp.1) _ (hsub hp.2)).hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right p.1 p.2)).fderiv

end RemovableSingularityLean.LocalGeometry
