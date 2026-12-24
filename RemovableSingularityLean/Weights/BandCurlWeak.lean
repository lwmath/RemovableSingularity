/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlField
public import RemovableSingularityLean.Weights.BandCurlTransfer
public import RemovableSingularityLean.Weights.BandCurlTrace
public import RemovableSingularityLean.Weights.BandCurlLabel
public import RemovableSingularityLean.Weights.BandRecenter
public import RemovableSingularityLean.Weights.BandMomentFieldGlue
import RemovableSingularityLean.Weights.BandSheetBound
import RemovableSingularityLean.Weights.BandEndpointAE
import RemovableSingularityLean.Weights.BandDomain
import RemovableSingularityLean.Weights.BandStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Quantitative weak curl of the physical field

§7. In each patch use the continuous unit normal of
a counting frame. The estimated density is the curl of the actual
field defined by the common averages. Only the absolute value of
the mixed term enters, independently of orientation.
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

theorem band_curl_weak (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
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
    ∃ C H : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
    (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) → ∀ N : ℕ, ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      ∀ (W : E3 → ℝ) (θ : ℝ), 0 < θ → θ ≤ 1 →
      (∀ z ∈ countDomain S M δ i, 0 < W z) → bandRegular E3 S (countDomain S M δ i) W →
      (∀ z ∈ countDomain S M δ i, relativeCurvatureRadius S z * ‖bandZ S W θ z‖ ≤ B₀) →
      ∀ {J : ℝ}, 1 ≤ J →
      let L := δ (i+1)*M
      let g := scaledKernel κ L J
      let T := bandLength L
      let I := countDomain S M δ (i+1)
      ∀ (A₀ : E3 → E3) (curl : E3 → ℝ),
      (∀ x ∈ I, ∀ q n r b, bandFrame S M δ i x q n r b →
        let Y := fun y => bandRaise x (bandHeightForm q b x y)
        let m := fun y => bandMass W (q x) (n x) (b y x)
        let Z := fun y => bandZ S W θ (bandHit q n b y x)
        A₀ x = (∫ u, bandA g θ r 0 (fun y => b y x) m T Y u ∂biasMeasure) ∧
        curl x = |edgeAverage r m g θ T (fun _ _ y => -tubeCross (gapBaseNormal S x x) (Y y)) Z 0|) →
      let V := fun x => ‖x‖⁻¹ • svProj (gapBaseNormal S x x) (A₀ x)
      ∀ c ∈ I, ∃ (n : E3 → E3) (O : Set E3) (D : E3 → ℝ), IsOpen O ∧ c ∈ O ∧ S ∩ O ⊆ I ∧
        (∀ x ∈ S ∩ O, ContDiffAt ℝ 1 n x ∧
          (gapBaseNormal S x x = n x ∨ gapBaseNormal S x x = -n x)) ∧
        IntegrableOn D (S ∩ O) μ ∧ higherLocalTest S O 1 D 0 (bandCurlFlux n V) 0 ∧
        ∀ᵐ x ∂(surfaceMeasure E3).restrict (S ∩ O),
          let d := relativeCurvatureRadius S x
          |‖x‖^2 * D x| ≤ curl x + ((C/J + ε)/d^2 +
            (bandExceptional S W θ L J).indicator (fun _ => H/d^2) x) := by
  obtain ⟨A,hA,hY⟩ := band_sheet_bound hN hW he hG htarget hk hsub hfin hball hs hp hstat hstable
  have h := band_neighbors hN hW he hG htarget hk hsub hfin hball hs hp hstat hstable
  obtain ⟨C,H,hC,hH,hc⟩ := band_curl_label hs h hA hB hκ hκs hn hone
  refine ⟨C,H,hC,hH,?_⟩
  intro δ hd hstep N ε hε
  filter_upwards [hY hd N,hc hd N hε,band_domains hs hp h hd hstep N,
    band_curl_field hN hW he hG htarget hk hsub hfin hball hs hp hstat hstable hd N,
    band_frame hs hp h hd hstep N] with M hy hv hdom hfield hframe
  intro i hi W θ hθ hθ' hw hreg hZ J hJ L g T I A₀ curl hphys V c hcc
  obtain ⟨p,n,s,a,hf⟩ := hframe i hi c hcc
  let w := bandLabelAverage s W p n a g θ T
  let Y := fun x => ∑ y ∈ s with y ≠ 0, bandHeightField S (bandHeight p a y) (w y) x
  let D := fun x => ∑ y ∈ s with y ≠ 0, bandCurlDensity S n (bandHeight p a y) (w y ∘ p) x
  have hj := zero_lt_one.trans_le hJ
  have hT : 0 < T := Real.exp_pos _
  have hg : Continuous g := (contDiff_scaledKernel hκ L J).continuous
  have hsup := scaledKernel_support hκs hj L
  have hi' : Integrable g := hg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsup)
  obtain ⟨O,ho,hco,hint,htest⟩ := hfield i hi c hcc p n s a hf hw hreg hg hi' θ hT
  obtain ⟨O₀,ho₀,hco₀,hI⟩ := band_moment_open hs hp hcc
  obtain ⟨U,hu,hcu,hu'⟩ := band_endpoint_ae hs hcc.1.1 hf T
  have hpatch : ∀ᶠ x in 𝓝[S] c, bandPatch S T x n s a ∧ DifferentiableAt ℝ p x ∧
      (∀ᶠ u in 𝓝 x, p u ∈ S) ∧ (∀ᶠ u in 𝓝[S] x, p u = u) := by
    filter_upwards [band_patch hf,nhdsWithin_le_nhds (hf.2.1.eventually (by simp)),
      nhdsWithin_le_nhds (eventually_eventually_nhds.mpr hf.2.2.1),
      eventually_eventually_nhdsWithin.mpr hf.2.2.2.1] with x h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂.differentiableAt one_ne_zero,h₃,h₄⟩
  obtain ⟨U₀,hu₀,hu₁⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpatch
  obtain ⟨R,hr,ho',hcr⟩ := _root_.mem_nhds_iff.mp hu₀
  let O' := O ∩ O₀ ∩ U ∩ R
  have hop : IsOpen O' := ((ho.inter ho₀).inter hu).inter ho'
  have hO : O' ⊆ O := fun _ hz => hz.1.1.1
  have hI' : S ∩ O' ⊆ I := fun _ hz => hI ⟨hz.1,hz.2.1.1.2⟩
  have hU : S ∩ O' ⊆ S ∩ U := fun _ hz => ⟨hz.1,hz.2.1.2⟩
  have hν (x) (hx : x ∈ S ∩ O') : ContDiffAt ℝ 1 n x ∧
      (gapBaseNormal S x x = n x ∨ gapBaseNormal S x x = -n x) := by
    have H' := (hu₁ ⟨hr hx.2.2,hx.1⟩).1
    exact ⟨H'.1,(H'.2.2.2.2.self_of_nhdsWithin hx.1).1⟩
  refine ⟨n,O',D,hop,⟨⟨⟨hco,hco₀⟩,hcu⟩,hcr⟩,hI',hν,
    hint.mono_set (inter_subset_inter_right _ hO),?_⟩
  have hae : ∀ᵐ x ∂(surfaceMeasure E3).restrict (S ∩ O'), Y x = V x ∧
      |‖x‖^2 * D x| ≤ curl x + ((C/J + ε)/relativeCurvatureRadius S x ^ 2 +
        (bandExceptional S W θ L J).indicator (fun _ => H/relativeCurvatureRadius S x ^ 2) x) := by
    filter_upwards [ae_restrict_mem ((measurableSet_gap_surface hs).inter hop.measurableSet),
      ae_restrict_of_ae_restrict_of_subset hU hu'] with x hx hep
    have hx' := hI' hx
    obtain ⟨hf',hdp,hm,hp₀⟩ := hu₁ ⟨hr hx.2.2,hx.1⟩
    obtain ⟨q,r,l,hq,hl,hl₀,hli,hle,hlr⟩ := band_recenter_data hs hx' hf' hep
      (fun n hn t ht => ((hdom i hi x hx' n hn).2.2 t ht).1)
    let b := fun y => a (l y) ∘ q
    obtain ⟨hdiff,hedge⟩ := hv i hi x hx' q (n ∘ q) r b hq (hy i hi x hx' _ _ _ _ hq)
      W θ hθ hθ' hw hreg hZ hJ hl
    have hpx := hp₀.self_of_nhdsWithin hx.1
    obtain ⟨hV,hD⟩ := band_curl_transfer hx.1 hx'.1.2.1 hT hpx hdp hm hp₀
      hf'.2.2.2.1 hq hl₀ hli hle hlr W g θ hdiff
    have hs' : Function.support g ⊆ Iic (L+J) := fun _ h => (hsup h).2
    have htrace := band_curl_trace hq hx'.1.2.1 hw hg hi' hs'
      ((integral_scaledKernel hj κ L).trans hone) hθ hT (scaledKernel_nonneg hn hj L)
      (hν x hx).2 hedge
    obtain ⟨ha,hcu'⟩ := hphys x hx' q (n ∘ q) r b hq
    unfold Y V D
    rw [hV,hD,ha,hcu',← htrace.1,inv_smul_smul₀ hx'.1.2.1.ne']
    exact ⟨rfl,htrace.2⟩
  refine ⟨(htest.mono hO).congr hop ?_,hae.mono fun _ h => h.2⟩
  filter_upwards [hae] with x hx
  exact ⟨rfl,congrArg (fun v => -tubeCross (n x) v) hx.1,rfl⟩

end RemovableSingularityLean.Weights
