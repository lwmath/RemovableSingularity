/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Density
public import RemovableSingularityLean.LocalGeometry.ChartIntegrand
import RemovableSingularityLean.LocalGeometry.ChartIntegrandSmooth
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Surface density and normals in a chart

§2. Transfer a regular defining equation to coordinates and
lift a Euclidean normal using the inverse metric. Evenness removes all
sign choices, including for C¹ deformations with no global orientation.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Set Filter
open scoped Bundle ContDiff Manifold Topology

local notation "I₃" => 𝓘(ℝ, E3)
local notation "I₁" => 𝓘(ℝ, ℝ)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N]
  {e : OpenPartialHomeomorph N E3} {T : Set N} {f : N → ℝ} {y : E3}

private theorem chart_deriv_apply {k : ℕ}
    (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target) (hy : y ∈ e.target)
    (hf : defines_surface_at k f T (e.symm y)) (v : E3) :
    mfderiv I₃ I₁ (f ∘ e.symm) y v =
      mfderiv I₃ I₁ f (e.symm y) (chartLift e y v) := by
  have hd : MDifferentiableAt I₃ I₁ f (e.symm y) := by
    by_contra hn
    exact hf.2.1 (mfderiv_zero_of_not_mdifferentiableAt hn)
  exact mfderiv_comp_apply y hd
    ((hs.contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)) v

/-- A regular local equation passes to coordinates without loss of regularity. -/
theorem defines_surface_at_chart {k : ℕ}
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hy : y ∈ e.target) (hf : defines_surface_at k f T (e.symm y)) :
    defines_surface_at k (f ∘ e.symm) (e '' (T ∩ e.source)) y := by
  have hs' := hs.contMDiffAt (e.open_target.mem_nhds hy)
  refine ⟨hf.1.comp y (hs'.of_le (by simp)), ?_, ?_⟩
  · intro hz
    apply hf.2.1
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := (chartLift_bijective he hs hy).2 w
    rw [← chart_deriv_apply hs hy hf v, hz]
    rfl
  · rw [inter_comm, e.image_source_inter_eq']
    filter_upwards [e.open_target.mem_nhds hy, hs'.continuousAt.eventually hf.2.2] with z hz h
    exact ⟨fun h' => h.mp h'.2, fun h' => ⟨hz, h.mpr h'⟩⟩

/-- Any choice of pointwise unit normals gives a continuous density for
an even integrand continuous off zero. Compare locally to the normalized
gradient of one defining equation. -/
theorem continuousOn_even_normal_density {A W : Set E3} {n : E3 → E3} {F : E3 × E3 → ℝ}
    (hn : ∀ y ∈ A ∩ W, ‖n y‖ = 1 ∧ ∃ g, defines_surface_at 1 g A y ∧
      ∀ v : E3, fderiv ℝ g y v = 0 → inner ℝ (n y) v = 0)
    (hc : ∀ y ∈ A ∩ W, ∀ z : E3, z ≠ 0 → ContinuousAt F (y, z))
    (he : ∀ y ∈ A ∩ W, ∀ z : E3, F (y, -z) = F (y, z)) :
    ContinuousOn (fun y => F (y, n y)) (A ∩ W) := by
  intro y hy
  obtain ⟨_, g, hg, _⟩ := hn y hy
  have hc' : ContDiffAt ℝ 1 g y := contMDiffAt_iff_contDiffAt.mp hg.1
  have hd : ContinuousAt (gradient g) y :=
    (InnerProductSpace.toDual ℝ E3).symm.continuous.continuousAt.comp
      (hc'.continuousAt_fderiv one_ne_zero)
  have hne : gradient g y ≠ 0 := by
    intro hz
    apply hg.2.1
    rw [mfderiv_eq_fderiv, ← toDual_gradient, hz, map_zero]
    ext v
    rfl
  let m := fun z => NormedSpace.normalize (gradient g z)
  have hm : ContinuousAt m y := (hd.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul hd
  have hm₀ : m y ≠ 0 :=
    norm_ne_zero_iff.mp ((NormedSpace.norm_normalize hne).trans_ne one_ne_zero)
  have hF : ContinuousAt (fun z => F (z, m z)) y :=
    (hc y hy _ hm₀).comp (f := fun z => (z, m z)) (x := y)
      (continuousAt_id.prodMk_nhds hm)
  refine hF.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hy
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hc'.eventually (by simp)),
    mem_nhdsWithin_of_mem_nhds (hd.eventually_ne hne),
    mem_nhdsWithin_of_mem_nhds hg.2.2.eventually_nhds] with z hz hcz hdz hez
  have hgz : defines_surface_at 1 g A z := by
    refine ⟨contMDiffAt_iff_contDiffAt.mpr hcz, ?_, hez⟩
    intro h
    apply hdz
    have hz' : fderiv ℝ g z = 0 := by
      rw [mfderiv_eq_fderiv] at h
      ext v
      exact DFunLike.congr_fun h v
    rw [gradient, hz', map_zero]
  obtain ⟨hnz, f, hf, ho⟩ := hn z hz
  have hmz : ‖m z‖ = 1 := NormedSpace.norm_normalize hdz
  have hor (v : E3) (hv : fderiv ℝ g z v = 0) : inner ℝ (m z) v = 0 := by
    rw [show m z = ‖gradient g z‖⁻¹ • gradient g z from rfl, real_inner_smul_left,
      inner_gradient_left, hv, mul_zero]
  have hsign : n z = m z ∨ n z = -m z := by
    apply hgz.normal_eq_or_eq_neg hf hz.1 (ν := m z) (η := n z)
    · exact norm_tangentSpace_vectorSpace.trans hmz
    · exact norm_tangentSpace_vectorSpace.trans hnz
    · rw [mfderiv_eq_fderiv]
      exact hor
    · rw [mfderiv_eq_fderiv]
      exact ho
  rcases hsign with h | h
  · rw [h]
  · rw [h, he z hz]

variable [IsManifold I₃ ∞ N] [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {G : (x : N) → TangentSpace I₃ x → ℝ}

/-- The area factor times the Riemannian density equals the Euclidean
integrand on a unit normal to the coordinate image. -/
theorem exists_chart_surface_density {a : ℝ}
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hG : elliptic_integrand G) (hy : y ∈ e.target) (hd : surface_density G T (e.symm y) a) :
    let A := e '' (T ∩ e.source)
    ∃ n : E3, ‖n‖ = 1 ∧
      surface_density (fun u v => chartIntegrand e G (u, v)) A y (chartIntegrand e G (y, n)) ∧
      chartIntegrand e G (y, n) = chartWeight e y * ‖chartNormal e y n‖ * a ∧
      ∃ g, defines_surface_at 1 g A y ∧
        ∀ v : E3, fderiv ℝ g y v = 0 → inner ℝ n v = 0 := by
  intro A
  have hx := hd.1
  obtain ⟨f, _, hf, _⟩ := hd.2
  have hg := defines_surface_at_chart he hs hy hf
  obtain ⟨ν, hn, ho⟩ := hg.exists_unit_normal
  let n : E3 := NormedSpace.fromTangentSpace (𝕜 := ℝ) y ν
  have hn' : ‖n‖ = 1 := norm_tangentSpace_vectorSpace.symm.trans hn
  have hA : y ∈ A := ⟨e.symm y, ⟨hx, e.map_target hy⟩, e.right_inv hy⟩
  refine ⟨n, hn', ⟨hA, f ∘ e.symm, ν, hg, hn, fun v => (ho v).mp, rfl⟩,
    ?_, f ∘ e.symm, hg, ?_⟩
  · let q := chartNormal e y n
    have hq : q ≠ 0 := by
      intro hz
      have hn0 := (chartNormal_bijective he hs hy).1 (hz.trans (map_zero _).symm)
      exact norm_ne_zero_iff.mp (hn'.trans_ne one_ne_zero) hn0
    have hq' : surface_density G T (e.symm y)
        (G (e.symm y) (NormedSpace.normalize q)) := by
      refine ⟨hx, f, NormedSpace.normalize q, hf, NormedSpace.norm_normalize hq, ?_, rfl⟩
      intro w hw
      obtain ⟨v, rfl⟩ := (chartLift_bijective he hs hy).2 w
      rw [NormedSpace.normalize, real_inner_smul_left, inner_chartNormal_chartLift he hs hy]
      have hv : inner ℝ n v = 0 :=
        (ho v).mp ((chart_deriv_apply hs hy hf v).trans hw)
      rw [hv, mul_zero]
    have hval := hG.1 (e.symm y) (NormedSpace.normalize q) ‖q‖
    rw [NormedSpace.norm_smul_normalize, abs_of_nonneg (norm_nonneg _)] at hval
    change chartWeight e y * G (e.symm y) q = chartWeight e y * ‖q‖ * a
    rw [hval, hd.unique hq' hG, mul_assoc]
  · intro v hv
    apply (ho v).mp
    rw [mfderiv_eq_fderiv]
    exact hv

/-- The area factor depends continuously on both the base point and the normal. -/
theorem continuousAt_chart_area_factor
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hy : y ∈ e.target) (z : E3) :
    ContinuousAt (fun p : E3 × E3 => chartWeight e p.1 * ‖chartNormal e p.1 p.2‖) (y, z) := by
  have hw : ContinuousAt (fun p : E3 × E3 => chartWeight e p.1) (y, z) :=
    (contDiffAt_chartWeight he hs hy).continuousAt.comp (x := (y, z)) (f := Prod.fst)
      continuousAt_fst
  refine hw.mul ?_
  simp_rw [norm_eq_sqrt_real_inner]
  have hn := contMDiffAt_chartNormal he hs hy z
  exact (hn.inner_bundle hn).continuousAt.sqrt

/-- Simultaneous normal, density and area factor for the entire localized
surface. Only the two scalar functions need to be continuous. -/
theorem exists_chart_density {W : Set E3} {d : N → ℝ}
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hG : elliptic_integrand G) (hw : W ⊆ e.target)
    (hd : ∀ x ∈ T ∩ e.symm '' W, surface_density G T x (d x)) :
    let A := e '' (T ∩ e.source)
    ∃ (n : E3 → E3) (D : E3 → ℝ),
      (∀ y ∈ A ∩ W, ‖n y‖ = 1 ∧
        surface_density (fun u v => chartIntegrand e G (u, v)) A y (D y) ∧
        D y = chartWeight e y * ‖chartNormal e y (n y)‖ * d (e.symm y) ∧
        ∃ g, defines_surface_at 1 g A y ∧
          ∀ v : E3, fderiv ℝ g y v = 0 → inner ℝ (n y) v = 0) ∧
      ContinuousOn D (A ∩ W) ∧
      ContinuousOn (fun y => chartWeight e y * ‖chartNormal e y (n y)‖) (A ∩ W) := by
  intro A
  have hx (y) (hy : y ∈ A ∩ W) : e.symm y ∈ T ∩ e.symm '' W := by
    refine ⟨?_, mem_image_of_mem e.symm hy.2⟩
    obtain ⟨x, ⟨hxt, hxs⟩, rfl⟩ := hy.1
    rwa [e.left_inv hxs]
  choose! n hn using fun y (hy : y ∈ A ∩ W) =>
    exists_chart_surface_density he hs hG (hw hy.2) (hd _ (hx y hy))
  have hnorm (y) (hy : y ∈ A ∩ W) := And.intro (hn y hy).1 (hn y hy).2.2.2
  refine ⟨n, fun y => chartIntegrand e G (y, n y), hn, ?_, ?_⟩
  · refine continuousOn_even_normal_density hnorm (fun y hy z hz =>
      (contDiffAt_chartIntegrand he hs hG (hw hy.2) hz).continuousAt) ?_
    intro y _ z
    simp only [chartIntegrand, map_neg, hG.map_neg]
  · refine continuousOn_even_normal_density
      (F := fun p => chartWeight e p.1 * ‖chartNormal e p.1 p.2‖) hnorm
      (fun y hy z _ => continuousAt_chart_area_factor he hs (hw hy.2) z) ?_
    intro y _ z
    simp only [map_neg, norm_neg]

end RemovableSingularityLean.LocalGeometry
