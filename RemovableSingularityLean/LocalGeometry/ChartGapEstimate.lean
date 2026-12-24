/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartStationary
public import RemovableSingularityLean.LocalGeometry.ChartBounds
public import RemovableSingularityLean.LocalGeometry.LogGapSheetData
public import RemovableSingularityLean.LocalGeometry.LogGapInterior
public import RemovableSingularityLean.LocalGeometry.LogGapPatchEstimate

/-!
# A uniform local comparison from manifold stationarity

§2. The normal displacement is Euclidean, after
putting both sheets in the same ambient chart. Choose the numerical
constants before the surfaces and the base point. Construct the surface
coordinates before imposing smallness in that frame.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Set Filter Manifold MeasureTheory Metric
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle Matrix.Norms.Frobenius

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}
  [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]
  {k : Set E3} {ρ : ℝ}

/-- The local positive-patch conclusion. The chart need not be centered
at the base point. The same constants work for every graph with the
stated interior margin and every compactly supported Lipschitz cutoff. -/
theorem exists_chart_gap_estimate
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (hG : elliptic_integrand G)
    (hk : IsCompact k) (hsub : k ⊆ e.target) (hρ : 0 < ρ) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ ρ ∧ 0 < C ∧
    ∀ (S T Ω Λ : Set N) (p : E3) (f : N → ℝ) (d : E3 → E3),
      let B := e '' (S ∩ e.source)
      let D := e '' (T ∩ e.source)
      stationary G S Ω → stationary G T Λ →
      Ω ∈ 𝓝 (e.symm p) → Λ ∈ 𝓝 (e.symm (p + d p)) →
      ball p (2 * ρ) ⊆ k → p + d p ∈ e.target →
      defines_surface_at 2 f S (e.symm p) → p ∈ B →
      ContDiffWithinAt ℝ 1 d B p → d p ≠ 0 →
      (∀ᶠ y in 𝓝[B] p, ∀ v, fderiv ℝ (f ∘ e.symm) y v = 0 → ⟪d y, v⟫ = 0) →
      (∀ᶠ y in 𝓝[B] p, y + d y ∈ D) →
      ∃ (X : Plane → E3) (s : Set Plane) (P : E3 →L[ℝ] Plane)
        (i : Plane → Plane →ₗᵢ[ℝ] E3) (b : Plane → Plane ≃L[ℝ] Plane),
        let n := fun x => NormedSpace.normalize (d (X x))
        let h := fun x => ‖d (X x)‖
        let A := gapShape n i b
        let R := fun x => gapRaise (b x).symm
        IsOpen s ∧ 0 ∈ s ∧ X 0 = p ∧ ContDiffOn ℝ 2 X s ∧ InjOn X s ∧
        (∃ K, LipschitzOnWith K X s) ∧ (∀ x ∈ s, P (X x - p) = x) ∧
        (∀ x ∈ s, X '' s ∈ 𝓝[B] (X x)) ∧ MapsTo X s B ∧
        MapsTo (fun x => X x + h x • n x) s D ∧
        ContDiffOn ℝ 1 n s ∧ ContDiffOn ℝ 1 h s ∧
        (∀ x ∈ s, 0 < h x) ∧ (∀ x ∈ s, ‖n x‖ = 1) ∧
        (∀ x ∈ s, ∀ v, ⟪n x, i x v⟫ = 0) ∧
        (∀ x ∈ s, HasFDerivAt X ((i x).toContinuousLinearMap.comp
          (b x).toContinuousLinearMap) x) ∧
        (∀ x ∈ s, HasFDerivAt n ((i x).toContinuousLinearMap.comp
          ((Matrix.toEuclideanLin (A x)).toContinuousLinearMap.comp
            (b x).toContinuousLinearMap)) x) ∧
        ((∀ x ∈ s, h x * (1 + ‖A x‖) + ‖R x (fderiv ℝ h x)‖ ≤ ε) →
        ∀ φ : Plane → ℝ, HasCompactSupport (s.domRestrict φ) → (∃ K, LipschitzOnWith K φ s) →
          let Z := fun x => R x (fderiv ℝ (fun y => Real.log (h y)) x)
          let D := fun x => ‖R x (fderiv ℝ φ x)‖ ^ 2 + (1 + ‖A x‖ ^ 2) * φ x ^ 2
          IntegrableOn D s (gapParamArea X) ∧
          IntegrableOn (fun x => φ x ^ 2 * ‖Z x‖ ^ 2) s (gapParamArea X) ∧
          (∫ x in s, φ x ^ 2 * ‖Z x‖ ^ 2 ∂gapParamArea X) ≤
            C * ∫ x in s, D x ∂gapParamArea X) := by
  have he' := contMDiffOn_of_mem_maximalAtlas he
  have hs' := contMDiffOn_symm_of_mem_maximalAtlas he
  obtain ⟨m, L, hm, hL, hu⟩ := chartIntegrand_bounds he' hs' hG hk hsub
  obtain ⟨ε, hε, hερ, hε', hsmall⟩ := exists_gap_threshold hρ hm hL
  refine ⟨ε, gapAbsorption m L, hε, hερ, gapAbsorption_pos hm hL, ?_⟩
  intro S T Ω Λ p f d B D hS hT hΩ hΛ hball ht hf hp hd hd' ho hg
  have hp' : p ∈ e.target := hsub (hball (mem_ball_self (by positivity)))
  have hb : ball p (2 * ρ) ⊆ interior k := interior_maximal hball isOpen_ball
  obtain ⟨X, u, P, i, b, hu', h0, hx, hX, hinj, hP, hcov, hbase, hgraph, hn, hh,
      hpos, hunit, hi, hframe, heq, hA, hdX, hdn⟩ :=
    exists_gap_sheet_data (defines_surface_at_chart he' hs' hp' hf) hp hd hd' ho hg
  let n := fun x => NormedSpace.normalize (d (X x))
  let h := fun x => ‖d (X x)‖
  let Y := fun x => X x + h x • n x
  have hy : Y 0 = p + d p := by simp only [Y, h, n, NormedSpace.norm_smul_normalize, hx]
  have hc : ContinuousOn Y u := hX.continuousOn.add (hh.continuousOn.smul hn.continuousOn)
  have hΩ' : e '' (e.source ∩ Ω) ∈ 𝓝 p := by
    rw [e.image_source_inter_eq']
    exact inter_mem (e.open_target.mem_nhds hp') ((e.continuousAt_symm hp').preimage_mem_nhds hΩ)
  have hΛ' : e '' (e.source ∩ Λ) ∈ 𝓝 (Y 0) := by
    rw [hy, e.image_source_inter_eq']
    exact inter_mem (e.open_target.mem_nhds ht) ((e.continuousAt_symm ht).preimage_mem_nhds hΛ)
  obtain ⟨s, hs, hs0, hsu, hl, hrel, hmarg, hΩs, hΛs⟩ :=
    exists_gap_interior hu' h0 hx hX hP (hcov u (hu'.mem_nhds h0)) hc hΩ' hΛ' hρ hb
  refine ⟨X, s, P, i, b, hs, hs0, hx, hX.mono hsu, hinj.mono hsu, hl,
    fun x ha => hP x (hsu ha), hrel, fun _ ha => hbase (hsu ha), fun _ ha => hgraph (hsu ha),
    hn.mono hsu, hh.mono hsu, fun _ ha => hpos _ (hsu ha), fun _ ha => hunit _ (hsu ha), fun _ ha => hi _ (hsu ha),
    fun _ ha => hdX _ (hsu ha), fun _ ha => hdn _ (hsu ha), ?_⟩
  intro hw
  exact gap_patch_estimate (G := chartIntegrand e G) (A := gapShape n i b)
    (chart_stationary he hG hS) (chart_stationary he hG hT) (chartIntegrand_smul e hG)
    hs (hX.mono hsu) (hn.mono hsu) (hh.mono hsu) (fun _ ha => hunit _ (hsu ha))
    (fun _ ha => hi _ (hsu ha)) (fun _ ha => hdX _ (hsu ha)) (fun _ ha => hdn _ (hsu ha))
    (fun v => (hframe v).mono hsu) (fun v => (heq v).mono hsu) (hA.mono hsu)
    (fun _ ha => hbase (hsu ha)) (fun _ ha => hgraph (hsu ha)) (fun _ ha => hpos _ (hsu ha))
    hε' hw isOpen_interior
    (fun _ ha _ hv => contDiffAt_chartIntegrand he' hs' hG (hsub (interior_subset ha)) hv)
    (fun y ha v hv => (hu y (interior_subset ha) v hv).2.1)
    (fun y ha v hv => (hu y (interior_subset ha) v hv).2.2)
    hm hL hsmall (fun x ha => (closedBall_subset_closedBall hερ).trans (hmarg x ha)) hΩs hΛs

end RemovableSingularityLean.LocalGeometry
