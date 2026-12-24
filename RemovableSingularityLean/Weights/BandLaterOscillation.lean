/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLaterChart
public import RemovableSingularityLean.Weights.BandLaterSmall
public import RemovableSingularityLean.Weights.BandCubeCover
public import RemovableSingularityLean.Weights.BandDiskSum
public import RemovableSingularityLean.Weights.BandMomentDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform oscillation of a later count on a retained cube

§6. Only the preceding inverse square moment enters
the count bound. The threshold is chosen before the weight, the
shell shift, the grid and the two centers.
-/

public section

namespace RemovableSingularityLean.Weights

open OneSidedCurvature Real
open Bundle Set Metric Filter Manifold MeasureTheory LocalGeometry RemovalCriteria
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem band_later_oscillation (he : ContMDiffOn I₃ I₃ ∞ φ φ.source)
    (hi : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {F : Set E3} (hF : IsCompact F) (hsub : F ⊆ φ.target)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖/20) ⊆ P₀ ∩ F)
    {S : Set E3} (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (h : bandNeighbors S) {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i)
    (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4)
    {k : ℝ → ℝ} (hk : Continuous k) (hsup : Function.support k ⊆ Icc (-1) 1)
    (hnn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    {d ϑ B K J ε : ℝ} (hd₀ : 0 < d) (hϑ : 0 < ϑ) (hϑ' : ϑ ≤ 1)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hj : 0 < J) (hε : 0 < ε) (i : ℕ)
    (hsep : δ (i+1)/d ≤ min (1/4) ((1/1000+1/20)*ϑ/12)) :
    ∀ᶠ M : ℝ in atTop, ∀ (W : E3 → ℝ) (θ : ℝ), ϑ/2 ≤ θ → θ ≤ 1 →
      (∀ x ∈ countDomain S M δ i, 0 < W x) →
      bandRegular E3 S (countDomain S M δ i) W →
      (∀ x ∈ countDomain S M δ i, relativeCurvatureRadius S x * ‖bandZ S W θ x‖ ≤ B) →
      (∫⁻ z in countInterior S M δ i, ENNReal.ofReal
        (W z * relativeCurvatureRadius S z ^ (-2 : ℝ)) ∂radialMeasure) ≤ ENNReal.ofReal K →
      let L := δ (i+1)*M
      let Φ := fun x => bandPhi S W k θ L J x (gapBaseNormal S x x)
      let V := {x ∈ S ∩ countBand M (i+1) | bandCutoff L ≤ relativeCurvatureRadius S x}
      ∀ t u, ∀ c ∈ V, ∀ x ∈ V,
        bandCube (bandIntermediate (d*M)) t u x = bandCube (bandIntermediate (d*M)) t u c →
          |Φ x - Φ c| ≤ ε := by
  obtain ⟨C,hC,hgap⟩ := band_common_gap he hi hG hF hsub
  obtain ⟨D,hD,hcover⟩ := band_common_cover hs hp h
  obtain ⟨_,_,hdisk⟩ := band_disk_family
  obtain ⟨b,_,hcost⟩ := band_disk_sum
  let A := 1+(54+2*C)
  let U := exp ((B+1)/4096)
  let K' := max 1 (b * U * K)
  have hK' : 0 < K' := zero_lt_one.trans_le (le_max_left _ _)
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hδ := hd (i+1)
  have hin : i ∈ Finset.range (i+1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  filter_upwards [hcover hδ 1 zero_lt_one,hdisk hs hp h hd hstep (i+1),
    hcost hs hp h hd hstep (i+1),band_domains hs hp h hd hstep (i+1),
    hball,initial_small (by norm_num : (0:ℝ) < 1/2) 0,
    band_length_small hδ,band_later_small hd₀ hδ hsep hA hB hϑ hϑ' hε,
    eventually_ge_atTop (2*(J + log K')/δ (i+1)),eventually_ge_atTop (0:ℝ)]
    with M Hcov Hdisk Hcost Hdom Hball Hinit HT Hsmall HJ HM
  intro W θ hlo hup hw hreg hZ hm L Φ V t u
  have hθ : 0 < θ := (half_pos hϑ).trans_le hlo
  have ht : |θ| ≤ 1 := by rwa [abs_of_pos hθ]
  have hL : 0 ≤ L := mul_nonneg hδ.le HM
  have hJ : J + log K' ≤ L/2 := by
    unfold L
    linarith only [(div_le_iff₀' hδ).mp HJ]
  have hcut : 0 < bandCutoff L := exp_pos _
  have hV (z) (hz : z ∈ V) : z ∈ countDomain S M δ (i+1) :=
    ⟨hz.1,Or.inr (by linarith only [hz.2,hcut])⟩
  have hpos (z) (hz : z ∈ V) (n) (hn : n = gapBaseNormal S z z ∨ n = -gapBaseNormal S z z) :
      (bandAtoms S z n (bandLength L)).Finite ∧ 0 ∈ bandSupport S z n (bandLength L) ∧
        ∀ s ∈ bandSupport S z n (bandLength L), 0 < bandMass W z n s := by
    obtain ⟨h₀,hf,hy⟩ := Hdom i hin z (hV z hz) n hn
    exact ⟨hf,(mem_band_support hf _).mpr h₀,
      fun s hs' => hw _ (hy _ ((mem_band_support hf _).mp hs')).1⟩
  have hsum := Hcost i hin W U K (exp_pos _) hK
    (fun z hz => (hw z (band_interior_subset hs hp hz)).le)
    (fun _ hz _ hw' => band_weight_comparison hs hp hw hreg ht hB hZ hz hw'.1.1) hm
  obtain ⟨hp₀,hp₁,hpT,hshort,ha⟩ := Hsmall
  have H (c) (hc : c ∈ V) (x) (hx : x ∈ V)
      (heq : bandCube (bandIntermediate (d*M)) t u x = bandCube (bandIntermediate (d*M)) t u c) :
      Φ x - Φ c ≤ ε := by
    have hc' : c ∈ S ∩ initialBand M (-1) := by
      obtain ⟨h₁,h₂,h₃⟩ := hc.1.2
      rw [Nat.cast_succ] at h₂ h₃
      exact ⟨hc.1.1,h₁,by linarith only [h₂,Nat.cast_nonneg (α := ℝ) i],
        by linarith only [h₃,Nat.cast_nonneg (α := ℝ) i]⟩
    have hc₀ := hc.1.2.1
    let a := cappedRadius S (‖c‖/100) c / 16384
    have hcap : cappedRadius S (‖c‖/100) c = 16384*a :=
      (mul_div_cancel₀ _ (by norm_num : (16384:ℝ) ≠ 0)).symm
    have hcap' := cappedRadius_le_cap (by positivity : 0 ≤ ‖c‖/100) S c
    have ha₀ : 0 < a := div_pos (cappedRadius_pos hs (by positivity) hc.1.1) (by norm_num)
    have hci := count_band_subset _ _ hc.1.2
    have ha₁ : 2*a ≤ 1 := by linarith only [hcap,hcap',(Hinit c hci).2.2]
    have ha₂ : closedBall c (2*a) ⊆ P₀ ∩ F :=
      (closedBall_subset_closedBall (by linarith only [hcap,hcap',hc₀])).trans (Hball c hci)
    have hrad : bandCutoff L*‖c‖ ≤ 16384*a := ((le_div_iff₀ hc₀).mp hc.2).trans_eq hcap
    obtain ⟨hsmall,herr⟩ := ha a ‖c‖ θ ha₀ hc₀ hrad hθ hup
    have hdist := band_cube_diameter (by rw [band_intermediate];exact exp_pos _) hc₀ heq
    have hb : ‖x-c‖ ≤ 1*bandIntermediate L*‖c‖ :=
      hdist.trans (mul_le_mul_of_nonneg_right (by rw [one_mul];exact hpT.trans HT.2) hc₀.le)
    obtain ⟨j,v,hv,_,hcx⟩ := Hcov c hc' hc.2
    obtain ⟨r,hr,_,y,hy,hyx⟩ := hcx x hx.1.1 hb
    have hg := (hgap hs hp hstat hstable ha₀ ha₁ ha₂ hv y
      (ball_subset_ball (by norm_num) hy)).1 0 hv.2.2.2.1 r hr
    have hT : bandLength L ≤ 8*D*(1*bandIntermediate L) := by
      rw [one_mul]
      exact HT.2.trans (le_mul_of_one_le_left ((exp_pos _).le.trans HT.2)
        (by linarith only [hD]))
    have hbound := band_later_chart hs hp hk hsup hnn hone hj hθ hϑ hϑ' hlo ht
      hw hreg hB hZ ha₀ hc₀ hv hC.le hp₀ hp₁ hK' hr hy hg
    dsimp only at hbound
    rw [hyx] at hbound
    obtain ⟨hf,hz,hm'⟩ := hpos c hc _ (Or.inl rfl)
    refine (hbound hL hJ hT hshort hsmall hdist hf hz ?_ hm'
      ((hsum c (hV c hc) _ (Or.inl rfl)).trans (le_max_right _ _)) (hpos x hx)).trans herr
    intro z hz'
    obtain ⟨_,_,hmem,hsub',hr'⟩ := (Hdisk i hin c (hV c hc) _ (Or.inl rfl)).2.2 z hz'
    exact ⟨hsub' hmem,le_trans (by linarith only [hcap,ha₀]) (hr' _ hmem).1⟩
  intro c hc x hx heq
  exact abs_sub_le_iff.mpr ⟨H c hc x hx heq,H x hx c hc heq.symm⟩

end RemovableSingularityLean.Weights
