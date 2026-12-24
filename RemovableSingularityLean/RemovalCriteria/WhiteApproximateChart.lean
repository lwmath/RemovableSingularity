/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteSecondTest
public import RemovableSingularityLean.RemovalCriteria.WhiteChartStationary

/-!
# Transport of approximate second variations through a chart

§1 and §3. Pull back both fields and their flows on the same window.
The energy functions are unchanged, so the comparison of their second
derivatives holds with the original error.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Set Filter Topology Bundle LocalGeometry
open scoped ContDiff Manifold Bundle

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}
  [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]
  {S : Set N} {p : N}

private theorem white_second_test_chart {W : Set N} {a : ℝ}
    {P : (x : N) → TangentSpace I₃ x} {Y : (y : E3) → TangentSpace I₃ y}
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (hG : elliptic_integrand G)
    (ho : IsOpen W) (hW : W ⊆ e.source) (hs : closure {x | P x ≠ 0} ⊆ W)
    (hy : ContMDiff I₃ (I₃).tangent 1 (fun y => TotalSpace.mk' E3 y (Y y)))
    (hsy : closure {y | Y y ≠ 0} ⊆ e '' W)
    (hYP : ∀ y ∈ e.target, mfderiv I₃ I₃ e.symm y (Y y) = P (e.symm y))
    (h : whiteSecondTest (N := E3) (fun y v => chartIntegrand e G (y, v))
      (e '' (S ∩ e.source)) (e '' W) Y a) :
    whiteSecondTest G S W P a := by
  have ht := (image_mono hW).trans e.mapsTo.image_subset
  obtain ⟨δ, Ψ, f, d, hδ, h0, hf, ha, hd, hd'⟩ := h
  obtain ⟨Φ, hΦ, hflow, him⟩ := white_chart_flow he hy (hsy.trans ht) (hs.trans hW) hYP h0 hf
  refine ⟨δ, Φ, f, d, hδ, hΦ, hflow, ?_, hd, hd'⟩
  intro t htime
  have henergy := ha t htime
  rw [him t htime S] at henergy
  have hback := white_chart_energy (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he) hG ht
    (e.isOpen_image_of_subset_source ho hW).measurableSet henergy
  have heq : e.symm '' (e '' W) = W := e.toPartialEquiv.symm_image_image_of_subset_source hW
  rwa [heq] at hback

theorem white_approximate_chart {V : Set E3}
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (hep : p ∈ e.source)
    (hG : elliptic_integrand G)
    (h : whiteApproximation (N := E3) (fun y v => chartIntegrand e G (y, v))
      (e '' (S ∩ e.source)) V (e p)) :
    whiteApproximation G S (e.source ∩ e ⁻¹' V) p := by
  intro P hp W ho hc hw hs D hD ε hε
  have hw' : closure W ⊆ e.source := hw.trans inter_subset_left
  have hW : W ⊆ e.source := subset_closure.trans hw'
  have hco := hc.image_of_continuousOn (e.continuousOn.mono hw')
  have hcl : closure (e '' W) ⊆ e '' closure W :=
    closure_minimal (image_mono subset_closure) hco.isClosed
  have hcompact := hco.of_isClosed_subset isClosed_closure hcl
  have htarget := hcl.trans ((image_mono hw').trans e.mapsTo.image_subset)
  have hsub : closure (e '' W) ⊆ V := by
    rintro y hy
    obtain ⟨x, hx, rfl⟩ := hcl hy
    exact (hw hx).2
  obtain ⟨Y, hy, hsy, hYP⟩ := white_chart_field he hp hc hw' hs
  have hD' := e.image_mem_nhds hep (inter_mem hD (e.open_source.mem_nhds hep))
  obtain ⟨Z, a, b, hz, hsz, hz₀, hZY, ha, hb, hab⟩ :=
    h Y hy (e '' W) (e.isOpen_image_of_subset_source ho hW) hcompact hsub hsy _ hD' ε hε
  obtain ⟨Q, hq, hsq, hQZ⟩ := exists_chart_variation_field he hz hcompact htarget hsz
  have heq : e.symm '' (e '' W) = W := e.toPartialEquiv.symm_image_image_of_subset_source hW
  rw [heq] at hsq
  have hd : e.MDifferentiable I₃ I₃ :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have hZQ (y) (hyt : y ∈ e.target) :
      mfderiv I₃ I₃ e.symm y (Z y) = Q (e.symm y) := by
    apply hd.mfderiv_injective (e.map_target hyt)
    rw [hQZ _ (e.map_target hyt), e.right_inv hyt]
    exact DFunLike.congr_fun (hd.comp_symm_deriv hyt) (Z y)
  refine ⟨Q, a, b, hq, hsq, ?_, ?_,
    white_second_test_chart he hG ho hW hs hy hsy hYP ha,
    white_second_test_chart he hG ho hW hsq hz hsz hZQ hb, hab⟩
  · filter_upwards [e.open_source.mem_nhds hep, (e.continuousAt hep).eventually hz₀]
      with x hx hx₀
    apply hd.mfderiv_injective hx
    rw [hQZ x hx, hx₀, map_zero]
  · intro x hx
    by_cases hxs : x ∈ e.source
    · have hnot : e x ∉ e '' (D ∩ e.source) := by
        rintro ⟨z, hz', hzx⟩
        exact hx ((e.injOn hz'.2 hxs hzx) ▸ hz'.1)
      have hxy := hZQ _ (e.map_source hxs)
      rw [hZY _ hnot, hYP _ (e.map_source hxs), e.left_inv hxs] at hxy
      exact hxy.symm
    · have hq₀ : Q x = 0 := Classical.byContradiction fun hn => hxs (hW (hsq (subset_closure hn)))
      have hp₀ : P x = 0 := Classical.byContradiction fun hn => hxs (hW (hs (subset_closure hn)))
      exact hq₀.trans hp₀.symm

end RemovableSingularityLean.RemovalCriteria
