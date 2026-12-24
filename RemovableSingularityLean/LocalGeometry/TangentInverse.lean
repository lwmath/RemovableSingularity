/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentProjection
public import RemovableSingularityLean.LocalGeometry.TangentCosine
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith

/-!
# Inverting projection onto a fixed tangent plane

§2. Complete the horizontal coordinates by a local regular
equation. Inclination control gives an invertible differential and
a uniform bound for the inverse on the zero slice.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

open OneSidedCurvature Metric
open scoped ENNReal NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {S K : Set Space} {x y n : Space} {f : Space → ℝ} {C R L : ℝ}

variable {i : Plane →ₗᵢ[ℝ] Space} {P : Space →L[ℝ] Plane} {m : Space}

variable {F : Plane → Space} {a : Plane}

/-- The derivative of any differentiable parametrization is tangential. -/
theorem tangent_normal_deriv_zero (hf : defines_surface_at 2 f S (F a))
    (hF : DifferentiableAt ℝ F a) (hm : ∀ᶠ z in 𝓝 a, F z ∈ S) (v : Plane) :
    ⟪gapLocalNormal f (F a), fderiv ℝ F a v⟫ = 0 := by
  apply ((gap_local_normal_eventually hf).self_of_nhds.2.2.2 (fderiv ℝ F a v)).mp
  have he : f ∘ F =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
    filter_upwards [hm, hF.continuousAt.eventually hf.2.2] with z hz h'
    exact h'.mp hz
  have hd := ((contMDiffAt_iff_contDiffAt.mp hf.1).differentiableAt (by decide)).hasFDerivAt
  have hz := (hd.comp a hF.hasFDerivAt).congr_of_eventuallyEq he.symm
  exact DFunLike.congr_fun (hz.unique (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) a)) v

theorem tangent_section_deriv (hS : embedded_surface S) (hn : ‖n‖ = 1)
    (hp : ∀ v, i (P v) + ⟪n, v⟫ • n = v) (hF : DifferentiableAt ℝ F a)
    (hm : ∀ᶠ z in 𝓝 a, F z ∈ S ∧ P (F z) - P x = z)
    (ht : 31 / 32 ≤ tangentCosine S n (F a)) :
    ‖fderiv ℝ F a‖ ≤ 4 / 3 := by
  obtain ⟨f, hf, he⟩ := exists_tangent_equation hS hm.self_of_nhds.1
  have hproj := P.hasFDerivAt.comp a hF.hasFDerivAt
  have hid : (fun z => P (F z) - P x) =ᶠ[𝓝 a] id := hm.mono fun _ h => h.2
  have hd := ((hproj.sub_const (P x)).congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id _)
  rw [tangentCosine, he] at ht
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  have hv : P (fderiv ℝ F a v) = v := DFunLike.congr_fun hd v
  exact (tangent_projection_bound hn (gap_local_normal_eventually hf).self_of_nhds.2.1 hp ht
    (tangent_normal_deriv_zero hf hF (hm.mono fun _ h => h.1) v)).trans_eq (by rw [hv])

/-- The local section has a two-sided inverse relative to the surface.
Its Lipschitz bound is independent of the neighborhood radius. -/
theorem exists_tangent_inverse (hS : embedded_surface S) (hy : y ∈ S) (hn : ‖n‖ = 1)
    (hp : ∀ v, i (P v) + ⟪n, v⟫ • n = v) (ht : 31 / 32 ≤ tangentCosine S n y)
    (x : Space) :
    ∃ (g : Plane → Space) (r : ℝ), 0 < r ∧ ContDiffAt ℝ 2 g (P y - P x) ∧
      LipschitzOnWith 2 g (ball (P y - P x) r) ∧ MapsTo g (ball (P y - P x) r) S ∧
      (∀ a ∈ ball (P y - P x) r, P (g a) - P x = a) ∧
      ∀ᶠ z in 𝓝[S] y, g (P z - P x) = z := by
  obtain ⟨f, hf, he⟩ := exists_tangent_equation hS hy
  have hc : ContDiffAt ℝ 2 f y := contMDiffAt_iff_contDiffAt.mp hf.1
  have hinj : Function.Injective (P.prod (fderiv ℝ f y)).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h₁ : P v = 0 := congrArg Prod.fst hv
    have h₂ : fderiv ℝ f y v = 0 := congrArg Prod.snd hv
    obtain ⟨_, hm, _, ho⟩ := (gap_local_normal_eventually hf).self_of_nhds
    rw [tangentCosine, he] at ht
    have h := tangent_projection_bound hn hm hp ht ((ho v).mp h₂)
    rw [h₁, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  have hd : Module.finrank ℝ Space = Module.finrank ℝ (Plane × ℝ) := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj
  let D := (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  let G := fun z => (P z - P x, f z)
  have hG : ContDiffAt ℝ 2 G y := (P.contDiff.contDiffAt.sub contDiffAt_const).prodMk hc
  have hD : HasFDerivAt G D.toContinuousLinearMap y :=
    (P.hasFDerivAt.sub_const (P x)).prodMk (hc.differentiableAt (by decide)).hasFDerivAt
  have h₂ : (2 : WithTop ℕ∞) ≠ 0 := by simp
  let J := hG.localInverse hD h₂
  let g := fun a => J (a, 0)
  have hcJ : ContDiffAt ℝ 2 J (G y) := hG.to_localInverse hD h₂
  have hJ : J (G y) = y := hG.localInverse_apply_image hD h₂
  have hr : ∀ᶠ w in 𝓝 (G y), G (J w) = w :=
    (hG.hasStrictFDerivAt hD h₂).eventually_right_inverse
  have hl : ∀ᶠ z in 𝓝 y, J (G z) = z :=
    (hG.hasStrictFDerivAt hD h₂).eventually_left_inverse
  have hGy : G y = (P y - P x, 0) := Prod.ext rfl (hf.2.2.self_of_nhds.mp hy)
  rw [hGy] at hcJ hJ hr
  have hcg : ContDiffAt ℝ 2 g (P y - P x) :=
    hcJ.comp (f := fun a : Plane => (a, (0 : ℝ))) _ (contDiffAt_id.prodMk contDiffAt_const)
  have hg : g (P y - P x) = y := hJ
  have hm : ∀ᶠ a in 𝓝 (P y - P x), g a ∈ S ∧ P (g a) - P x = a := by
    have hlim := hcg.continuousAt.tendsto
    rw [hg] at hlim
    have hu : Tendsto (fun a : Plane => (a, (0 : ℝ))) (𝓝 (P y - P x)) (𝓝 (P y - P x, 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hu.eventually hr, hlim.eventually hf.2.2] with a ha ha'
    exact ⟨ha'.mpr (congrArg Prod.snd ha), congrArg Prod.fst ha⟩
  have hb := tangent_section_deriv hS hn hp (hcg.differentiableAt (by decide)) hm (by rwa [hg])
  have hb' : ‖fderiv ℝ g (P y - P x)‖₊ < 2 := by
    rw [← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_ofNat]
    linarith
  obtain ⟨V, hV, hL⟩ :=
    (hcg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith_of_nnNorm_lt 2 hb'
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hV hm)
  refine ⟨g, r, hr, hcg, hL.mono (hsub.trans inter_subset_left),
    fun _ ha => (hsub ha).2.1, fun _ ha => (hsub ha).2.2, ?_⟩
  filter_upwards [hl.filter_mono nhdsWithin_le_nhds, hf.2.2.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz hz' hzS
  change J (P z - P x, f z) = z at hz
  rw [hz'.mp hzS] at hz
  exact hz

end RemovableSingularityLean.LocalGeometry
