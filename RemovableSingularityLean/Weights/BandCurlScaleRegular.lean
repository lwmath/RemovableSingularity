/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlScaleContinuous
public import RemovableSingularityLean.Weights.BandCurlScaleFlux
import RemovableSingularityLean.Weights.BandCurlScaleSize
import RemovableSingularityLean.Weights.BandMomentZCount
import RemovableSingularityLean.Weights.BandCubeContinuous
import RemovableSingularityLean.Weights.BandSheetBound
import RemovableSingularityLean.Weights.BandNeighbors
import RemovableSingularityLean.Weights.BandDomain
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Tactic.NormNum

/-!
# The annulus fields used by the radial trace estimate

§7. Apply the physical bounds for every actual label
in a common frame. The constants are chosen before the exponents,
kernel, radii, and the number of counting steps.
-/

public section

namespace RemovableSingularityLean.Weights

open Bundle Set Metric Filter Manifold Real LocalGeometry RemovalCriteria OneSidedCurvature
open OrderedLine MeasureTheory InnerProductSpace IntrinsicFlux
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

local notation "μ" => surfaceMeasure E3

theorem band_curl_scale_regular (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : closedBall (0:E3) 1 ⊆ φ.target)
    {S K : Set E3} (hK : IsCompact K) (hsub : K ⊆ closedBall (0:E3) 1)
    (hfin : surfaceMeasure E3 (S ∩ K) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ K)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀) :
    let F := fun y n => chartIntegrand φ G (y,n)
    let D := relativeCurvatureRadius S
    let ν := fun x => gapBaseNormal S x x
    ∃ C K₀ : ℝ, 0 < C ∧ 0 < K₀ ∧ ∀ {δ : ℕ → ℝ}, (∀ l, 0 < δ l) →
    (∀ l : ℕ, 1 ≤ l → δ (l+1)/δ l ≤ 1/4) → ∀ m : ℕ, ∀ᶠ M : ℝ in atTop,
    ∀ i ∈ Finset.range m, ∀ {W : E3 → ℝ}, (∀ x ∈ countDomain S M δ i, 0 < W x) →
    bandRegular E3 S (countDomain S M δ i) W →
    ∀ {k : ℝ → ℝ} {L θ : ℝ}, Continuous k → Integrable k → Function.support k ⊆ Iic L →
    (∫ t, k t = 1) → 0 < θ → (∀ t, 0 ≤ k t) →
    ∀ {Y₀ : E3 → E3} {square mass : E3 → ℝ},
    let T := bandLength (δ (i+1)*M)
    let I := countDomain S M δ (i+1)
    let W₀ := fun x => ‖x‖⁻¹ • svProj (ν x) (Y₀ x)
    (∀ x ∈ I, ∀ p n s a, bandFrame S M δ i x p n s a →
      let b := fun y => a y x
      let w := fun y => bandMass W (p x) (n x) (b y)
      let Z := fun y => bandRaise x (bandHeightForm p a x y)
      let P := joP F (x,ν x)
      let av := fun B : ℝ → ℝ => ∫ u, bandA k θ s 0 b w T B u ∂biasMeasure
      Y₀ x = (∫ u, bandA k θ s 0 b w T Z u ∂biasMeasure) ∧
        square x = av (fun y => P (Z y) (Z y)) ∧ mass x = av (fun _ => 1)) →
    ContinuousOn W₀ I ∧
    ∀ {R : ℝ}, 0 < R →
    let V := {z : E3 | R • z ∈ S} ∩ {z | 1/64 < ‖z‖ ∧ ‖z‖ < 1/4}
    let U := V ∩ {y : E3 | R • y ∈ I}
    let J := fun y : E3 => F ((0:E3) + R • y)
    let Y := fun y : E3 => R • W₀ (R • y)
    let P := fun y => joP J (y,gapBaseNormal V y y)
    let A := fun y : E3 => (R/‖R • y‖)^2 * square (R • y)
    let Z := fun y => svAreaFactor • fluxIntrinsicTensor J V y (Y y)
    embedded_surface V → ContinuousOn Y U ∧ ContinuousOn Z U ∧
    ∀ y ∈ U, let x := R • y
      P y (Y y) (Y y) ≤ A y ∧ 0 ≤ A y ∧ 0 ≤ mass x ∧ mass x ≤ 1 ∧
      ∀ s B : ℝ, 0 ≤ s → 0 ≤ B → s ≤ B*(‖x‖/R)*D x →
        s * ‖Y y‖ ≤ B*C ∧ s * ‖Z y‖ ≤ svAreaFactor * (K₀*(B*C)) ∧
          s^2 * A y ≤ K₀*(B*C)^2 := by
  intro F D ν
  obtain ⟨C,hC,hb⟩ := band_sheet_bound hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
  obtain ⟨K₀,hK₀,hP⟩ := band_moment_z_tensor he hG htarget
  have hc := (band_cube_continuous (g := fun _ => 1) he hG htarget hs hp
    (fun _ _ _ _ _ _ => ⟨contDiffAt_const,rfl⟩)).2
  have hN' := band_neighbors hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
  have hF (x) (hx : x ∈ S) : ContDiffAt ℝ 3 (Function.uncurry F) (x,ν x) :=
    contDiffAt_chartIntegrand (contMDiffOn_of_mem_maximalAtlas he)
      (contMDiffOn_symm_of_mem_maximalAtlas he) hG (htarget (ball_subset_closedBall (hp.1 hx).1))
      (norm_ne_zero_iff.mp ((norm_gapBaseNormal hs hx).trans_ne one_ne_zero))
  refine ⟨C,K₀,hC,hK₀,?_⟩
  intro δ hd hstep m
  filter_upwards [hb hd m,band_domains hs hp hN' hd hstep m,
    band_frame hs hp hN' hd hstep m] with M hbound hdom hfr
  intro i hi W hw hr k L θ hk hi' hsu hone hθ hn Y₀ square mass T I W₀ hval
  have hw₀ : ContinuousOn W₀ I := band_curl_scale_continuous (Y₀ := Y₀) hs (hfr i hi)
    (fun x hx n hn t ht => ((hdom i hi x hx n hn).2.2 t ht).1) hw hr hk hi' hsu hone hθ hn
    (fun x hx p n s a hf => (hval x hx p n s a hf).1)
  refine ⟨hw₀,?_⟩
  intro R hR V U J Y P A Z hv
  refine band_curl_scale_flux (Y₀ := Y₀) (I := I) (C := C) (square := square) (mass := mass)
    (F := F) hs hR hv (chartIntegrand_smul φ hG) hc hK₀.le hw₀ ?_
  intro x hx P'
  have hd' : 0 ≤ D x := (div_nonneg (Real.exp_pos _).le (by norm_num : (0:ℝ) ≤ 10)).trans
    ((show bandCutoff (δ (i+1)*M) / 10 < D x from hx.2.resolve_left (Nat.succ_ne_zero i)).le)
  obtain ⟨p,n,s,a,hf⟩ := hfr i hi x hx
  obtain ⟨heq,hsq,hm⟩ := hval x hx p n s a hf
  obtain ⟨hb',hp'⟩ := hP hs hp x hx.1.1
  refine ⟨hd',hb',?_⟩
  rw [hsq,hm]
  exact band_curl_scale_size (F := F) (Y₀ := Y₀) hf hx.1.2.1 hw hk hi' hsu hone hθ
    (show 0 < T from Real.exp_pos _) hn hd' hC.le hK₀.le (hF x hx.1.1)
    (chartIntegrand_smul φ hG x) (norm_gapBaseNormal hs hx.1.1) hb' hp'
    (hbound i hi x hx p n s a hf) heq

end RemovableSingularityLean.Weights
