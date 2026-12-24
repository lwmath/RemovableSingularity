/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Inverting projection on a slab

§4. Complete the projection by a defining equation and invert
the resulting coordinates. On the zero slice the derivative of the
inverse is tangential. The assumed bound on nearby tangent vectors
therefore gives the Lipschitz constant on a small convex disk.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_slab_inverse {S : Set E3} {P : E3 →L[ℝ] Plane} {y : E3}
    (hs : embedded_surface S) (hy : y ∈ S)
    (hb : ∀ᶠ z in 𝓝[S] y, ∀ v : E3, ⟪gapBaseNormal S z z,v⟫ = 0 → ‖v‖ ≤ 2 * ‖P v‖)
    (x : E3) :
    ∃ (g : Plane → E3) (r : ℝ), 0 < r ∧ ContDiffAt ℝ 2 g (P y - P x) ∧
      LipschitzOnWith 2 g (ball (P y - P x) r) ∧ MapsTo g (ball (P y - P x) r) S ∧
      (∀ a ∈ ball (P y - P x) r, P (g a) - P x = a) ∧
      ∀ᶠ z in 𝓝[S] y, g (P z - P x) = z := by
  obtain ⟨f,hf,he⟩ := exists_tangent_equation hs hy
  have hc : ContDiffAt ℝ 2 f y := contMDiffAt_iff_contDiffAt.mp hf.1
  have hinj : Function.Injective (P.prod (fderiv ℝ f y)).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h₁ : P v = 0 := congrArg Prod.fst hv
    have h₂ : fderiv ℝ f y v = 0 := congrArg Prod.snd hv
    have h := hb.self_of_nhdsWithin hy v (by
      rw [he]
      exact ((gap_local_normal_eventually hf).self_of_nhds.2.2.2 v).mp h₂)
    rw [h₁,norm_zero,mul_zero] at h
    exact norm_le_zero_iff.mp h
  have hd : Module.finrank ℝ E3 = Module.finrank ℝ (Plane × ℝ) := by
    rw [Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj
  let D := (LinearEquiv.ofBijective _ ⟨hinj,hsurj⟩).toContinuousLinearEquiv
  let G := fun z => (P z - P x,f z)
  have hG : ContDiffAt ℝ 2 G y := (P.contDiff.contDiffAt.sub contDiffAt_const).prodMk hc
  have hD : HasFDerivAt G D.toContinuousLinearMap y :=
    (P.hasFDerivAt.sub_const (P x)).prodMk (hc.differentiableAt (by decide)).hasFDerivAt
  have h₂ : (2 : WithTop ℕ∞) ≠ 0 := by simp
  let J := hG.localInverse hD h₂
  let g := fun a => J (a,0)
  have hcJ : ContDiffAt ℝ 2 J (G y) := hG.to_localInverse hD h₂
  have hJ : J (G y) = y := hG.localInverse_apply_image hD h₂
  have hr : ∀ᶠ w in 𝓝 (G y), G (J w) = w :=
    (hG.hasStrictFDerivAt hD h₂).eventually_right_inverse
  have hl : ∀ᶠ z in 𝓝 y, J (G z) = z :=
    (hG.hasStrictFDerivAt hD h₂).eventually_left_inverse
  have hGy : G y = (P y - P x,0) := Prod.ext rfl (hf.2.2.self_of_nhds.mp hy)
  rw [hGy] at hcJ hJ hr
  have hcg : ContDiffAt ℝ 2 g (P y - P x) :=
    hcJ.comp (f := fun a : Plane => (a,(0 : ℝ))) _ (contDiffAt_id.prodMk contDiffAt_const)
  have hlim : Tendsto g (𝓝 (P y - P x)) (𝓝 y) := by
    simpa only [show g (P y - P x) = y from hJ] using hcg.continuousAt.tendsto
  have hm : ∀ᶠ a in 𝓝 (P y - P x), g a ∈ S ∧ P (g a) - P x = a := by
    have hu : Tendsto (fun a : Plane => (a,(0 : ℝ))) (𝓝 (P y - P x)) (𝓝 (P y - P x,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hu.eventually hr,hlim.eventually hf.2.2] with a ha ha'
    exact ⟨ha'.mpr (congrArg Prod.snd ha),congrArg Prod.fst ha⟩
  have hrel : Tendsto g (𝓝 (P y - P x)) (𝓝[S] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,hm.mono fun _ h => h.1⟩
  obtain ⟨r,hr',hsub⟩ := Metric.mem_nhds_iff.mp
    (hm.and ((hcg.eventually (by decide)).and (hrel.eventually hb)))
  refine ⟨g,r,hr',hcg,?_,fun _ ha => (hsub ha).1.1,fun _ ha => (hsub ha).1.2,?_⟩
  · have hdiff : ∀ a ∈ ball (P y - P x) r, DifferentiableAt ℝ g a :=
      fun _ ha => (hsub ha).2.1.differentiableAt (by decide)
    refine (convex_ball _ _).lipschitzOnWith_of_nnNorm_fderiv_le hdiff ?_
    intro a ha
    rw [← NNReal.coe_le_coe,coe_nnNorm,NNReal.coe_ofNat]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_two
    intro v
    have hm' := (eventually_mem_set.mpr (isOpen_ball.mem_nhds ha)).mono fun _ hz => (hsub hz).1
    have hid : (fun z => P (g z) - P x) =ᶠ[𝓝 a] id := hm'.mono fun _ h => h.2
    have hproj := P.hasFDerivAt.comp a (hdiff a ha).hasFDerivAt
    have hd' := ((hproj.sub_const (P x)).congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id _)
    have hv : P (fderiv ℝ g a v) = v := DFunLike.congr_fun hd' v
    obtain ⟨k,hk,he'⟩ := exists_tangent_equation hs (hsub ha).1.1
    refine ((hsub ha).2.2 (fderiv ℝ g a v) ?_).trans_eq (by rw [hv])
    rw [he']
    exact tangent_normal_deriv_zero hk (hdiff a ha) (hm'.mono fun _ h => h.1) v
  filter_upwards [hl.filter_mono nhdsWithin_le_nhds,hf.2.2.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz hz' hzS
  change J (P z - P x,f z) = z at hz
  rw [hz'.mp hzS] at hz
  exact hz

end RemovableSingularityLean.OneSidedCurvature
