/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandBaseError
public import RemovableSingularityLean.Weights.BandStep
public import RemovableSingularityLean.Weights.BandMeasurable
public import RemovableSingularityLean.Weights.BandFirstPhi
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith

/-!
# The first normalized weight on the selected sequence

§6. The previous moment controls both
the first count and the loss of mass. On the core the new mass is
one. The zero extension uses the larger domain for the next count.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)


open RemovalCriteria MeasureTheory
open scoped InnerProductSpace
local notation "μ" => surfaceMeasure E3

theorem band_first_weight {S : Set E3} {α : ℝ} (hs : embedded_surface S)
    (hp : proper_in S P₀) (h : bandNeighbors S) (hstart : bandStart S α)
    (ha : 0 < α) (ha' : α ≤ 1) :
    ∃ η K C : ℝ, 0 < η ∧ η < 1 ∧ 0 < K ∧ 1 ≤ C ∧ ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (dyadicRate (growthArea S) ∘ j) atTop (𝓝 α) ∧
      (∀ ε ∈ Ioc (0:ℝ) 1, ∀ b : ℝ, ∀ γ : ℝ, 0 < γ → ∀ᶠ i in atTop,
        let M := initialScale (j i)
        let W := initialWeight S α ε M
        let g := fun x => W x * relativeCurvatureRadius S x ^ (-(2 + η))
        0 < initialMass S α ε M ∧
        Real.exp (-γ * M) ≤ (initialMass S α ε M)⁻¹ ∧
        (initialMass S α ε M)⁻¹ ≤ Real.exp (γ * M) ∧
        IntegrableOn W (S ∩ initialBand M 0) radialMeasure ∧
        (∫ x in S ∩ initialBand M 0, W x ∂radialMeasure) = 1 ∧
        (∀ x ∈ S, 0 < W x ∧
          ‖‖x‖ • gapBaseGradient S (fun y => Real.log (W y)) x -
            α • (‖x‖ • gapBaseGradient S (fun y => Real.log ‖y‖) x)‖ ≤ ε) ∧
        IntegrableOn g (S ∩ initialBand M b) radialMeasure ∧
        (∫ x in S ∩ initialBand M b, g x ∂radialMeasure) ≤ K ∧
        ∀ A : Set E3, MeasurableSet A → A ⊆ initialBand M b →
          (∀ x ∈ A, M / 4 ≤ |logRadius x - M|) →
          (∫ x in S ∩ A, g x ∂radialMeasure) ≤ K * Real.exp (-ε * M / 5)) ∧
      ∀ {k : ℝ → ℝ}, Continuous k → Function.support k ⊆ Icc (-1) 1 →
      (∀ v, 0 ≤ k v) → (∫ v, k v = 1) → Function.Even k →
      ∀ {J ε : ℝ}, 0 < J → ε ∈ Ioc (0:ℝ) 1 →
      ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
      (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) →
      ∀ᶠ q in atTop,
        let M := initialScale (j q)
        let W := initialWeight S α ε M
        let L := δ 1*M
        let Φ := countPhi S W k α L J
        let e := bandBaseError K ε (δ 1) M
        let A := countDomain S M δ 1
        let R := countCore S M δ 1
        e < 1 ∧ 1-e ≤ (∫ x in R, W x ∂radialMeasure) ∧
        (∀ x ∈ A, -log C ≤ Φ x ∧ Φ x ≤ L) ∧
        ∀ c : ℝ, 0 ≤ c →
        let Z := countNormalizer R W Φ c
        let V := countWeight R W Φ c
        0 < Z ∧ Z ≤ C ^ c / (1-e) ∧ Measurable (A.indicator V) ∧
        IntegrableOn V R radialMeasure ∧ (∫ x in R, V x ∂radialMeasure) = 1 ∧
        ∀ x ∈ A, 0 < V x ∧ V x ≤ C ^ c / (1-e) * exp (c*L) * W x := by
  obtain ⟨η,K,C,hη,hη',hK,hC,j,hj,ht,hinit,hphi⟩ := band_first_phi hs hp h hstart ha ha'
  refine ⟨η,K,C,hη,hη',hK,hC,j,hj,ht,hinit,?_⟩
  intro k hk hk' hnn hone he J ε hJ hε δ hd hstep
  have hm := initial_scale_top.comp hj.tendsto_atTop
  have herr := (band_base_error hε.1 (hd 1) K).1.comp hm
  filter_upwards [hinit ε hε 0 1 zero_lt_one,hphi hk hk' hnn hone he hJ hε hd hstep,
    hm.eventually (eventually_ge_atTop 400),herr.eventually (gt_mem_nhds zero_lt_one),
    hm.eventually (band_measurable hs hp h hd 1)] with q hq hb hM hsmall hmeas
  intro M W L Φ e A R
  obtain ⟨_,_,_,hi,h1,hw,hg,hbound,htail⟩ := hq
  have hret : 1-e ≤ ∫ x in R, W x ∂radialMeasure := by
    unfold e bandBaseError
    rw [← sub_sub]
    exact band_base_loss hs hp hM hη (fun y hy => (hw y hy).1.le) hi h1 δ hg hbound htail
  have hΦ (x) (hx : x ∈ A) : -log C ≤ Φ x ∧ Φ x ≤ L := (hb x hx _ (Or.inl rfl)).2
  refine ⟨hsmall,hret,hΦ,?_⟩
  intro c hc
  have hW : Measurable W := by
    have hl : Measurable logRadius := measurable_norm.log.neg
    unfold W initialWeight initialProfile
    fun_prop
  have hA := count_domain_measurable hs hp M δ 1
  have hsub : R ⊆ A := count_core_subset _ _ _ _
  have hi' : IntegrableOn W R radialMeasure :=
    hi.mono_set (fun _ hx => ⟨hx.1.1,count_band_subset _ _ hx.1.2⟩)
  exact band_step (count_core_measurable hs hp M δ 1) hA hsub hc (zero_lt_one.trans_le hC)
    hsmall (fun _ hx => (hw _ hx.1.1).1) hW hi' hret
    (hmeas 0 (by simp) A hA (Subset.refl _) hW hk hk' hJ α) hΦ

end RemovableSingularityLean.Weights
