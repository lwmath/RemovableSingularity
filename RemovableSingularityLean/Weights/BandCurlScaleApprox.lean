/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlScaleContinuous
public import RemovableSingularityLean.Weights.BandCurlScaleProjection
import RemovableSingularityLean.Weights.BandNeighbors
import RemovableSingularityLean.Weights.BandDomain
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Tactic.NormNum

/-!
# Local ambient approximation of the field on the actual annulus

§7. Take any smooth coefficient in the ambient space
near the physical point. The result covers the scalar components
of both the projected average and its flux.
-/

public section

namespace RemovableSingularityLean.Weights

open Bundle Set Metric Filter Manifold Real LocalGeometry RemovalCriteria OneSidedCurvature
open OrderedLine MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

local notation "μ" => surfaceMeasure E3

theorem band_curl_scale_approx (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : closedBall (0:E3) 1 ⊆ φ.target)
    {S K : Set E3} (hK : IsCompact K) (hsub : K ⊆ closedBall (0:E3) 1)
    (hfin : surfaceMeasure E3 (S ∩ K) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ K)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀) :
    ∀ {δ : ℕ → ℝ}, (∀ l, 0 < δ l) →
    (∀ l : ℕ, 1 ≤ l → δ (l+1)/δ l ≤ 1/4) → ∀ m : ℕ, ∀ᶠ M : ℝ in atTop,
    ∀ i ∈ Finset.range m, ∀ {W : E3 → ℝ}, (∀ x ∈ countDomain S M δ i, 0 < W x) →
    bandRegular E3 S (countDomain S M δ i) W →
    ∀ {k : ℝ → ℝ} {L θ : ℝ}, Continuous k → Integrable k → Function.support k ⊆ Iic L →
    (∫ t, k t = 1) → 0 < θ → (∀ t, 0 ≤ k t) →
    ∀ {Y₀ : E3 → E3},
    let T := bandLength (δ (i+1)*M)
    let I := countDomain S M δ (i+1)
    let W₀ := fun x => ‖x‖⁻¹ • svProj (gapBaseNormal S x x) (Y₀ x)
    (∀ x ∈ I, ∀ p n s a, bandFrame S M δ i x p n s a →
      let b := fun y => a y x
      let w := fun y => bandMass W (p x) (n x) (b y)
      let Z := fun y => bandRaise x (bandHeightForm p a x y)
      Y₀ x = (∫ u, bandA k θ s 0 b w T Z u ∂biasMeasure)) →
    ∀ {R : ℝ}, 0 < R →
    let V := {z : E3 | R • z ∈ S} ∩ {z | 1/64 < ‖z‖ ∧ ‖z‖ < 1/4}
    let U := V ∩ {y : E3 | R • y ∈ I}
    ∀ c ∈ U, ∀ {f : E3 → ℝ} {A : E3 → E3 →L[ℝ] ℝ},
      ContDiffAt ℝ 1 A (R • c) → (∀ᶠ z in 𝓝[U] c, f z = A (R • z) (W₀ (R • z))) →
      ∃ O : Set E3, IsOpen O ∧ c ∈ O ∧
        ∃ (ψ : ℕ → E3 → ℝ) (G : E3 → E3), (∀ n, ContDiff ℝ ∞ (ψ n)) ∧
          TendstoUniformlyOn ψ f atTop (U ∩ O) ∧ MemLp G 2 ((μ).restrict (U ∩ O)) ∧
          Tendsto (fun n => eLpNorm (gradient (ψ n) - G) 2 ((μ).restrict (U ∩ O))) atTop (𝓝 0) := by
  intro δ hd hstep m
  have hh := band_curl_scale_sobolev hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
    hd m
  have hN' := band_neighbors hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
  filter_upwards [hh,band_domains hs hp hN' hd hstep m,
    band_frame hs hp hN' hd hstep m] with M hbound hdom hfr
  intro i hi W hw hr k L θ hk hi' hsu hone hθ hn Y₀ T I W₀ hval R hR V U c hc f A hA hf
  obtain ⟨p,n,s,a,hframe⟩ := hfr i hi (R • c) hc.2
  have hx := band_curl_scale_representation (Y₀ := Y₀) hs
    (fun x hx n hn t ht => ((hdom i hi x hx n hn).2.2 t ht).1) hw hk hi' hsu hone hθ hn
    hval (R • c) hc.2 p n s a hframe
  let w := bandLabelAverage s W p n a k θ T
  let F := fun t => bandHeightField S (bandHeight p a t) (w t)
  let v := fun t (z : E3) => A (R • z) (F t (R • z))
  have ht : Tendsto (fun z : E3 => R • z) (𝓝[U] c) (𝓝[I] (R • c)) :=
    (continuous_id.const_smul R).continuousWithinAt.tendsto_nhdsWithin (fun _ hz => hz.2)
  refine band_curl_scale_sum (A := s.filter (fun t => t ≠ 0)) (u := v) ?_ ?_
  · filter_upwards [hf,ht.eventually hx] with z hz hz'
    change W₀ (R • z) = ∑ t ∈ s with t ≠ 0, F t (R • z) at hz'
    rw [hz,hz',map_sum]
  intro t ht
  obtain ⟨ht',ht₀⟩ := Finset.mem_filter.mp ht
  obtain ⟨hd',e,j,u,hunit,hj,hu,hu₀,_,hB⟩ := hbound i hi (R • c) hc.2 p n s a hframe t ht' ht₀
  exact band_curl_scale_projection_limit (S := S) (V := U) (F := F t) hR (fun _ hz => hz.1.1) hd' hunit hj hu hu₀
    hA (hB hw hr hk hi' θ)

end RemovableSingularityLean.Weights
