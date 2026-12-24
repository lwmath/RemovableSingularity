/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentField
public import RemovableSingularityLean.Weights.BandMomentFieldTrace
public import RemovableSingularityLean.Weights.BandMomentFieldTransfer
public import RemovableSingularityLean.Weights.BandRecenter
public import RemovableSingularityLean.Weights.BandChartExchange
import RemovableSingularityLean.Weights.BandSheetBound
import RemovableSingularityLean.Weights.BandEndpointAE
import RemovableSingularityLean.Weights.BandDomain
import RemovableSingularityLean.Weights.BandStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The local weak equation with quantitative edge error

§6 and §7. On each patch the same density D
represents the negative divergence in the weak equation and in
the edge estimate. The vector field V uses physical units. Thus
the scaled quantities are ‖x‖ • V x and ‖x‖² * D x.
-/

public section

namespace RemovableSingularityLean.Weights

open InnerProductSpace OrderedLine Set Metric Filter Topology MeasureTheory Bundle Manifold LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace ContDiff Manifold Bundle ENNReal

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) 1
local notation "P₀" => (B \ {(0 : E3)})
local notation "μ" => surfaceMeasure E3

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem band_moment_weak_edge (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : K ⊆ φ.target)
    {S k : Set E3} (hk : IsCompact k) (hsub : k ⊆ K) (hfin : μ (S ∩ k) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    {B₀ : ℝ} (hB : 0 ≤ B₀)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ 1 κ) (hκs : Function.support κ ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ κ v) (hone : ∫ v, κ v = 1) :
    let F := fun y w => chartIntegrand φ G (y,w)
    ∃ C H K₀ : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ 0 ≤ K₀ ∧ ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
    (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) → ∀ N : ℕ, ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      ∀ c ∈ countDomain S M δ (i+1), ∀ p n s a, bandFrame S M δ i c p n s a →
      ∀ (W : E3 → ℝ) (θ : ℝ), 0 < θ → θ ≤ 1 →
      (∀ z ∈ countDomain S M δ i, 0 < W z) → bandRegular E3 S (countDomain S M δ i) W →
      (∀ z ∈ countDomain S M δ i, relativeCurvatureRadius S z * ‖bandZ S W θ z‖ ≤ B₀) →
      ∀ {J : ℝ}, 1 ≤ J →
      let L := δ (i+1)*M
      let g := scaledKernel κ L J
      let T := bandLength L
      let w := bandLabelAverage s W p n a g θ T
      let V := fun x => ∑ y ∈ s with y ≠ 0, bandHeightField S (bandHeight p a y) (w y) x
      ∃ (O : Set E3) (D : E3 → ℝ), IsOpen O ∧ c ∈ O ∧ IntegrableOn D (S ∩ O) μ ∧
        higherLocalTest S O 1 D 0 (bandHeightFlux F S V) 0 ∧
      ∀ᵐ x ∂(surfaceMeasure E3).restrict (countDomain S M δ (i+1) ∩ O),
      ∃ q r b, bandFrame S M δ i x q (n ∘ q) r b ∧
      let d := relativeCurvatureRadius S x
      let ν := gapBaseNormal S x x
      let Y := fun y => bandRaise x (bandHeightForm q b x y)
      let m := fun y => bandMass W (q x) ((n ∘ q) x) (b y x)
      let Z := fun y => bandZ S W θ (bandHit q (n ∘ q) b y x)
      let P := joP F (x,ν)
      let Q := fun (_ : Bias) (_ y : ℝ) => (toDual ℝ E3).symm (P (Y y))
      let U := ∑ j ∈ switchPairs r 0 T, bandSwitchFactor P Y j * switchRectangle r m g θ j
      let av := fun Z₀ : ℝ → ℝ => ∫ u, bandA g θ r 0 (fun y => b y x) m T Z₀ u ∂biasMeasure
      (0 ≤ U ∧ U ≤ K₀ / d^2) ∧
      ∀ e : Fin 2 → E3, Orthonormal ℝ e → (∀ j, ⟪ν,e j⟫ = 0) →
      let A := fun j => gapTangentialShape S (gapBaseNormal S x) x (e j)
      ‖x‖ • V x = svProj ν (∫ u, bandA g θ r 0 (fun y => b y x) m T Y u ∂biasMeasure) ∧
      |‖x‖^2 * D x - av (fun y => P (Y y) (Y y)) -
        av (fun _ => 1) * (‖x‖^2 * joQ F (x,ν) e A) + edgeAverage r m g θ T Q Z 0 - U| ≤
          (C/J + ε)/d^2 + (bandExceptional S W θ L J).indicator (fun _ => H/d^2) x := by
  intro F
  obtain ⟨A,hA,hY⟩ := band_sheet_bound hN hW he hG htarget hk hsub hfin hball hs hp hstat hstable
  have h := band_neighbors hN hW he hG htarget hk hsub hfin hball hs hp hstat hstable
  obtain ⟨C,H,K₀,hC,hH,hK₀,hc⟩ := band_chart_exchange he hG htarget hs hp h hA hB hκ hκs hn hone
  refine ⟨C,H,K₀,hC,hH,hK₀,?_⟩
  intro δ hd hstep N ε hε
  have hhalf := half_pos hε
  filter_upwards [hY hd N,hc hd N hhalf,band_domains hs hp h hd hstep N,
    band_moment_field hN hW he hG htarget hk hsub hfin hball hs hp hstat hstable hd N hhalf]
    with M hy hv hdom hfield
  intro i hi c hcc p n s a hf W θ hθ hθ' hw hreg hZ J hJ L g T w V
  have hj := zero_lt_one.trans_le hJ
  have hT : 0 < T := Real.exp_pos _
  have hg : Continuous g := (contDiff_scaledKernel hκ L J).continuous
  have hsup := scaledKernel_support hκs hj L
  have hi' : Integrable g := hg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsup)
  obtain ⟨E,Z',ht⟩ := hfield i hi c hcc p n s a hf
  obtain ⟨O,ho,hco,hfrm,hres,hint,htest⟩ := ht hw hreg hg hi' θ hT
  obtain ⟨U,hu,hcu,hu'⟩ := band_endpoint_ae hs hcc.1.1 hf T
  have hpatch : ∀ᶠ x in 𝓝[S] c, bandPatch S T x n s a ∧ DifferentiableAt ℝ p x ∧
      (∀ᶠ u in 𝓝 x, p u ∈ S) ∧ (∀ᶠ u in 𝓝[S] x, p u = u) := by
    filter_upwards [band_patch hf,nhdsWithin_le_nhds (hf.2.1.eventually (by simp)),
      nhdsWithin_le_nhds (eventually_eventually_nhds.mpr hf.2.2.1),
      eventually_eventually_nhdsWithin.mpr hf.2.2.2.1] with x h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂.differentiableAt one_ne_zero,h₃,h₄⟩
  obtain ⟨U₀,hu₀,hu₁⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpatch
  obtain ⟨R,hr,ho',hcr⟩ := _root_.mem_nhds_iff.mp hu₀
  let O' := O ∩ U ∩ R
  let D := fun x => ∑ y ∈ s with y ≠ 0,
    bandHeightDensity F S (bandHeight p a y) (w y ∘ p) (E y) (Z' y) x
  have hop : IsOpen O' := (ho.inter hu).inter ho'
  have hO : O' ⊆ O := fun _ hz => hz.1.1
  refine ⟨O',D,hop,⟨⟨hco,hcu⟩,hcr⟩,hint.mono_set (inter_subset_inter_right _ hO),
    htest.mono hO,?_⟩
  let I := countDomain S M δ (i+1) ∩ O'
  have hI : I ⊆ S ∩ O := fun _ hz => ⟨hz.1.1.1,hO hz.2⟩
  have hI' : I ⊆ S ∩ U := fun _ hz => ⟨hz.1.1.1,hz.2.1.2⟩
  filter_upwards [ae_restrict_mem ((count_domain_measurable hs hp M δ (i+1)).inter
    hop.measurableSet),ae_restrict_of_ae_restrict_of_subset hI hres,
    ae_restrict_of_ae_restrict_of_subset hI' hu'] with x hx hres' hep
  obtain ⟨hf',hdp,hm,hp₀⟩ := hu₁ ⟨hr hx.2.2,hx.1.1.1⟩
  obtain ⟨q,r,l,hq,hl,hl₀,hli,hle,hlr⟩ := band_recenter_data hs hx.1 hf' hep
    (fun n hn t ht => ((hdom i hi x hx.1 n hn).2.2 t ht).1)
  let b := fun y => a (l y) ∘ q
  obtain ⟨hdiff,hU,hedge⟩ := hv i hi x hx.1 q (n ∘ q) r b hq (hy i hi x hx.1 _ _ _ _ hq)
    W θ hθ hθ' hw hreg hZ hJ hl
  obtain ⟨hpx,hframe⟩ := hfrm x (hI hx)
  obtain ⟨hV,hD,hgerm⟩ := band_moment_field_transfer hx.1.1.1 hx.1.1.2.1 hT hpx hdp hm hp₀
    hf'.2.2.2.1 hq hl₀ hli hle hlr F W g θ E Z' hdiff
  refine ⟨q,r,b,hq,?_⟩
  intro d ν Y m Z P Q U₀ av
  refine ⟨hU,?_⟩
  intro e he' ht' A'
  have hν : ‖ν‖ = 1 := norm_gapBaseNormal hs hx.1.1.1
  have hF : ContDiffAt ℝ 3 (Function.uncurry F) (x,ν) :=
    contDiffAt_chartIntegrand (contMDiffOn_of_mem_maximalAtlas he)
      (contMDiffOn_symm_of_mem_maximalAtlas he) hG (htarget (ball_subset_closedBall (hp.1 hx.1.1.1).1))
      (norm_ne_zero_iff.mp (hν.trans_ne one_ne_zero))
  have hs' : Function.support g ⊆ Iic (L+J) := fun _ h => (hsup h).2
  have htrace := band_moment_field_trace (F := F) hq hx.1.1.2.1 hw hg hi' hs'
    ((integral_scaledKernel hj κ L).trans hone) hθ hT (scaledKernel_nonneg hn hj L)
    (E ∘ l) (Z' ∘ l) e (div_nonneg hhalf.le (sq_nonneg d))
    hF (chartIntegrand_smul φ hG x) hν he' ht' (fun y hy hne => by
      have hy' : l y ∈ s.filter (fun y => y ≠ 0) := Finset.mem_filter.mpr ⟨(hle y hy).1,
        (hli.injOn.ne hy hq.2.2.2.2.2.2.2.1 hne).trans_eq hl₀⟩
      obtain ⟨hf₁,hf₂⟩ := hframe _ hy'
      exact ⟨hf₁,hf₂,(congrArg abs (hgerm y hy hne)).symm.trans_le (hres' _ hy')⟩) hedge
  unfold V D
  rw [hV,hD]
  refine ⟨htrace.1,htrace.2.trans_eq ?_⟩
  rw [add_right_comm,← add_div,show C/J + ε/2 + ε/2 = C/J + ε by linarith]

end RemovableSingularityLean.Weights