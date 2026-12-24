/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandHeightSurface
import Mathlib.Order.Filter.Finite
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The local divergence of the averaged height field

§6. Sum the actual surface equations over
the moving labels on one open set. The frames and weak columns are
chosen before the weight. The same columns occur in the simultaneous
relative error bounds and in the density for the sum.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory Bundle Manifold LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace ContDiff Manifold Bundle ENNReal

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) 1
local notation "P₀" => (B \ {(0 : E3)})
local notation "μ" => surfaceMeasure E3

private theorem band_moment_sum_test {S O : Set E3} {F : E3 → E3 → ℝ}
    {s : Finset ℝ} {f : ℝ → E3 → ℝ} {V : ℝ → E3 → E3}
    (ht : ∀ y ∈ s, higherLocalTest S O 1 (f y) 0 (bandHeightFlux F S (V y)) 0) :
    higherLocalTest S O 1 (fun z => ∑ y ∈ s, f y z) 0
      (bandHeightFlux F S (fun z => ∑ y ∈ s, V y z)) 0 := by
  intro ψ hψ hO
  let d := fun y => higherTestDensity S 1 (f y) 0 (bandHeightFlux F S (V y)) 0 ψ
  have he : higherTestDensity S 1 (fun z => ∑ y ∈ s, f y z) 0
      (bandHeightFlux F S (fun z => ∑ y ∈ s, V y z)) 0 ψ =
      fun z => ∑ y ∈ s, d y z := by
    funext z
    simp only [d,higherTestDensity,bandHeightFlux,Real.rpow_zero,one_mul,zero_mul,zero_smul,
      zero_add,map_sum,inner_neg_left,sum_inner,Finset.mul_sum,Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
  have hi (y) (hy : y ∈ s) : IntegrableOn (d y) S μ := (ht y hy ψ hψ hO).1
  rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_eq_zero fun y hy => (ht y hy ψ hψ hO).2

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem band_moment_field (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : K ⊆ φ.target)
    {S k : Set E3} (hk : IsCompact k) (hsub : k ⊆ K) (hfin : μ (S ∩ k) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀) :
    let F := fun y w => chartIntegrand φ G (y,w)
    ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) → ∀ N : ℕ, ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      ∀ c ∈ countDomain S M δ (i+1), ∀ p m s a, bandFrame S M δ i c p m s a →
      let h := bandHeight p a
      let r := s.filter (fun y => y ≠ 0)
      ∃ (E Z : ℝ → E3 → Fin 2 → E3), ∀ {W : E3 → ℝ},
      (∀ z ∈ countDomain S M δ i, 0 < W z) → bandRegular E3 S (countDomain S M δ i) W →
      ∀ {κ : ℝ → ℝ}, Continuous κ → Integrable κ → ∀ θ : ℝ, ∀ {t : ℝ}, 0 < t →
      let w := bandLabelAverage s W p m a κ θ t
      let f := fun y => bandHeightDensity F S (h y) (w y ∘ p) (E y) (Z y)
      let Y := fun z => ∑ y ∈ r, bandHeightField S (h y) (w y) z
      let D := fun z => ∑ y ∈ r, f y z
      ∃ O : Set E3, IsOpen O ∧ c ∈ O ∧
        (∀ z ∈ S ∩ O, p z = z ∧ ∀ y ∈ r, Orthonormal ℝ (E y z) ∧
          ∀ j, ⟪gapBaseNormal S z z,E y z j⟫ = 0) ∧
        (∀ᵐ z ∂(surfaceMeasure E3).restrict (S ∩ O), ∀ y ∈ r,
          let A := fun j => gapTangentialShape S (gapBaseNormal S z) z (E y z j)
          |bandHeightResidual F z (gapBaseNormal S z z) (E y z) A (h y) (Z y z)| ≤
            ε / relativeCurvatureRadius S z ^ 2) ∧
        IntegrableOn D (S ∩ O) μ ∧ higherLocalTest S O 1 D 0 (bandHeightFlux F S Y) 0 := by
  intro F δ hd N ε hε
  filter_upwards [band_height_surface_hit hN hW he hG htarget hk hsub hfin hball
    hs hp hstat hstable hd N hε] with M hm
  intro i hi c hc p m s a hf h r
  choose! E Z ht using fun y (hy : y ∈ r) =>
    hm i hi c hc p m s a hf y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
  refine ⟨E,Z,?_⟩
  intro W hw hreg κ hκ hκ' θ t ht' w f Y D
  choose! U ho hu hfrm hres hint htest using fun y (hy : y ∈ r) =>
    ht y hy hw hreg hκ hκ' θ ht'
  obtain ⟨V,hv,hv'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hf.2.2.2.1
  obtain ⟨V₀,hsub',ho',hc'⟩ := _root_.mem_nhds_iff.mp hv
  let O := V₀ ∩ ⋂ y ∈ r, U y
  have hU (y) (hy : y ∈ r) : O ⊆ U y := fun _ hz => mem_iInter₂.mp hz.2 y hy
  have hS (y) (hy : y ∈ r) : S ∩ O ⊆ S ∩ U y := inter_subset_inter_right _ (hU y hy)
  refine ⟨O,ho'.inter (isOpen_biInter_finset ho),⟨hc',mem_iInter₂.mpr hu⟩,?_,?_,?_,?_⟩
  · intro z hz
    exact ⟨hv' ⟨hsub' hz.2.1,hz.1⟩,fun y hy => (hfrm y hy z (hS y hy hz)).2⟩
  · exact (Finset.eventually_all r).mpr fun y hy =>
      ae_restrict_of_ae_restrict_of_subset (hS y hy) (hres y hy)
  · exact integrable_finsetSum r fun y hy => (hint y hy).mono_set (hS y hy)
  · exact band_moment_sum_test (f := f) (V := fun y => bandHeightField S (h y) (w y))
      fun y hy => (htest y hy).mono (hU y hy)

end RemovableSingularityLean.Weights