/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlHeight
import Mathlib.Tactic.NormNum
import Mathlib.Order.Filter.Finite
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Local weak curl of the averaged field

§7. Sum the weak identities over all nonzero labels in
one patch. A continuous choice of normal is only used on that patch.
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

private theorem band_curl_sum_test {S O : Set E3} {n : E3 → E3}
    {s : Finset ℝ} {f : ℝ → E3 → ℝ} {V : ℝ → E3 → E3}
    (ht : ∀ y ∈ s, higherLocalTest S O 1 (f y) 0 (bandCurlFlux n (V y)) 0) :
    higherLocalTest S O 1 (fun z => ∑ y ∈ s, f y z) 0
      (bandCurlFlux n (fun z => ∑ y ∈ s, V y z)) 0 := by
  intro ψ hψ hO
  let d := fun y => higherTestDensity S 1 (f y) 0 (bandCurlFlux n (V y)) 0 ψ
  have he : higherTestDensity S 1 (fun z => ∑ y ∈ s, f y z) 0
      (bandCurlFlux n (fun z => ∑ y ∈ s, V y z)) 0 ψ =
      fun z => ∑ y ∈ s, d y z := by
    funext z
    simp only [d,higherTestDensity,bandCurlFlux,← tubeCrossL_apply,Real.rpow_zero,one_mul,zero_mul,zero_smul,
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

theorem band_curl_field (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : K ⊆ φ.target)
    {S k : Set E3} (hk : IsCompact k) (hsub : k ⊆ K) (hfin : μ (S ∩ k) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀) :
    ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) → ∀ N : ℕ,
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      ∀ c ∈ countDomain S M δ (i+1), ∀ p n s a, bandFrame S M δ i c p n s a →
      ∀ {W : E3 → ℝ}, (∀ z ∈ countDomain S M δ i, 0 < W z) →
      bandRegular E3 S (countDomain S M δ i) W →
      ∀ {κ : ℝ → ℝ}, Continuous κ → Integrable κ → ∀ θ : ℝ, ∀ {t : ℝ}, 0 < t →
      let h := bandHeight p a
      let r := s.filter (fun y => y ≠ 0)
      let w := bandLabelAverage s W p n a κ θ t
      let f := fun y => bandCurlDensity S n (h y) (w y ∘ p)
      let Y := fun z => ∑ y ∈ r, bandHeightField S (h y) (w y) z
      let D := fun z => ∑ y ∈ r, f y z
      ∃ O : Set E3, IsOpen O ∧ c ∈ O ∧
        IntegrableOn D (S ∩ O) μ ∧ higherLocalTest S O 1 D 0 (bandCurlFlux n Y) 0 := by
  intro δ hd N
  filter_upwards [band_height_product_hit hN hW he hG htarget hk hsub hfin hball
    hs hp hstat hstable (by norm_num : (1:ℝ) < 2) hd N zero_lt_one] with M hm
  intro i hi c hc p n s a hf W hw hreg κ hκ hκ' θ t ht h r w f Y D
  have hlocal (y) (hy : y ∈ r) : ∃ U : Set E3, IsOpen U ∧ c ∈ U ∧
      IntegrableOn (f y) (S ∩ U) μ ∧
      higherLocalTest S U 1 (f y) 0 (bandCurlFlux n (bandHeightField S (h y) (w y))) 0 := by
    obtain ⟨hy,hne⟩ := Finset.mem_filter.mp hy
    obtain ⟨hd',e,j,u,H,W',hn,hj,hu,h₀,_⟩ := hm i hi c hc p n s a hf y hy hne
    exact band_curl_height_test hs hd' hn hj hu h₀ hc.1.2.1 hf hy hne hw hreg hκ hκ' θ ht
  choose! U ho hu hint htest using hlocal
  let O := ⋂ y ∈ r, U y
  have hU (y) (hy : y ∈ r) : O ⊆ U y := fun _ hz => mem_iInter₂.mp hz y hy
  have hS (y) (hy : y ∈ r) : S ∩ O ⊆ S ∩ U y := inter_subset_inter_right _ (hU y hy)
  refine ⟨O,isOpen_biInter_finset ho,mem_iInter₂.mpr hu,?_,?_⟩
  · exact integrable_finsetSum r fun y hy => (hint y hy).mono_set (hS y hy)
  · exact band_curl_sum_test (f := f) (V := fun y => bandHeightField S (h y) (w y))
      fun y hy => (htest y hy).mono (hU y hy)

end RemovableSingularityLean.Weights
