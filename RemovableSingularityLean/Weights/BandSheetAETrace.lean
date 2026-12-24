/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSheetBound
public import RemovableSingularityLean.Weights.BandAETrace

/-!
# Edge estimate on supplied height jets of the stable surface
-/

public section

namespace RemovableSingularityLean.Weights

open InnerProductSpace Set Metric Filter Topology MeasureTheory Bundle Manifold LocalGeometry OneSidedCurvature OrderedLine
open scoped RealInnerProductSpace ContDiff Manifold Bundle ENNReal

local notation "I₃" => 𝓘(ℝ, E3)
local notation "Ball₀" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) 1
local notation "P₀" => (Ball₀ \ {(0 : E3)})
local notation "μ" => surfaceMeasure E3

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem band_sheet_ae_trace (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : K ⊆ φ.target)
    {S k : Set E3} (hk : IsCompact k) (hsub : k ⊆ K) (hfin : μ (S ∩ k) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)

    {B : ℝ} (hB : 0 ≤ B)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ 1 κ) (hκs : Function.support κ ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ κ v) (hone : ∫ v, κ v = 1) :
    let F := fun y n => chartIntegrand φ G (y,n)
    ∃ C H K' : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ 0 ≤ K' ∧ ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
    (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) → ∀ N : ℕ, ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      ∀ᵐ x ∂(surfaceMeasure E3).restrict (countDomain S M δ (i+1)),
      ∃ p n s a, bandFrame S M δ i x p n s a ∧
      ∀ (W : E3 → ℝ) (θ : ℝ), 0 < θ → θ ≤ 1 →
      (∀ z ∈ countDomain S M δ i, 0 < W z) → bandRegular E3 S (countDomain S M δ i) W →
      (∀ z ∈ countDomain S M δ i, relativeCurvatureRadius S z * ‖bandZ S W θ z‖ ≤ B) →
      ∀ {J : ℝ}, 1 ≤ J →
      let L := δ (i+1)*M
      let g := scaledKernel κ L J
      let T := bandLength L
      let d := relativeCurvatureRadius S x
      let Y := fun y => bandRaise x (bandHeightForm p a x y)
      let m := fun z => bandMass W (p x) (n x) (a z x)
      let Z := fun y => bandZ S W θ (bandHit p n a y x)
      let P := joP F (x,gapBaseNormal S x x)
      let Q := fun (_ : Bias) (_ y : ℝ) => (toDual ℝ E3).symm (P (Y y))
      let U := ∑ b ∈ switchPairs s 0 T, bandSwitchFactor P Y b * switchRectangle s m g θ b
      (∀ y ∈ s, y ≠ 0 → DifferentiableAt ℝ (bandLabelAverage s W p n a g θ T y) x) ∧
      (0 ≤ U ∧ U ≤ K' / d^2) ∧
      ∀ e : Fin 2 → E3, Orthonormal ℝ e → (∀ j, ⟪gapBaseNormal S x x,e j⟫ = 0) →
      let ν := gapBaseNormal S x x
      let D := fun j => gapTangentialShape S (gapBaseNormal S x) x (e j)
      let c := bandLabelAverage s W p n a g θ T
      let f := bandHeight p a
      let av := fun V : ℝ → ℝ => ∫ u, bandA g θ s 0 (fun y => a y x) m T V u ∂biasMeasure
      ∀ (B' : ℝ → Fin 2 → E3) {η : ℝ}, 0 ≤ η →
        (∀ y ∈ s, y ≠ 0 → |bandHeightResidual F x ν e D (f y) (B' y)| ≤ η / d^2) →
        |(∑ y ∈ s with y ≠ 0, bandProductTrace F x ν e D (f y) (c y) (B' y)) -
          av (fun y => P (Y y) (Y y)) - av (fun _ => 1) * (‖x‖^2 * joQ F (x,ν) e D) +
          edgeAverage s m g θ T Q Z 0 - U| ≤ (C/J + ε + η)/d^2 +
            (bandExceptional S W θ L J).indicator (fun _ => H/d^2) x := by
  intro F
  obtain ⟨A,hA,hY⟩ := band_sheet_bound hN hW he hG htarget hk hsub hfin hball hs hp hstat hstable
  have h := band_neighbors hN hW he hG htarget hk hsub hfin hball hs hp hstat hstable
  obtain ⟨C,H,K',hC,hH,hK',hc⟩ := band_ae_trace he hG htarget hs hp h hA hB hκ hκs hn hone
  refine ⟨C,H,K',hC,hH,hK',?_⟩
  intro δ hd hstep N ε hε
  filter_upwards [hY hd N, hc hd hstep N hε] with M hy hv
  intro i hi
  filter_upwards [hv i hi,ae_restrict_mem (count_domain_measurable hs hp M δ (i+1))] with x hx hx'
  obtain ⟨p,n,s,a,hf,hr⟩ := hx
  exact ⟨p,n,s,a,hf,hr (hy i hi x hx' p n s a hf)⟩

end RemovableSingularityLean.Weights
