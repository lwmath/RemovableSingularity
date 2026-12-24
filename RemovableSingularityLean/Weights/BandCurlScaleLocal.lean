/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlScaleArea
public import RemovableSingularityLean.Weights.BandCurlOrientation
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.Ring

/-!
# Local divergence and curl in annulus coordinates

§7. Use a common open set for both tests. The sign of
the curl belongs to a local normal only. The absolute value of the
density agrees almost everywhere with the rescaled physical one.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory OneSidedCurvature LocalGeometry IntrinsicFlux
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "μ" => surfaceMeasure E3
local notation "Ω" => (Set.preimage (fun z : E3 => ‖z‖) (Ioo (1/64:ℝ) (1/4)))

variable {S : Set E3} {R : ℝ} {I : Set E3} {F : E3 → E3 → ℝ} {Y : E3 → E3}
local notation "X" => (fun y : E3 => R • y)
local notation "V" => (Set.preimage X S ⊓ Ω)

private theorem band_curl_scale_test (hs : embedded_surface S) (hR : 0 < R)
    (hv : embedded_surface V) {O : Set E3} {d : E3 → ℝ} {L Z : E3 → E3}
    (ht : higherLocalTest S O 1 d 0 L 0) (he : ∀ y ∈ V, Z y = R • L (R • y)) :
    higherLocalTest V (Ω ∩ X ⁻¹' O) 1 (fun y => R^2 * d (R • y)) 0 Z 0 := by
  intro ψ hψ hsub
  let a := fun x : E3 => R⁻¹ • x
  let v := ψ ∘ a
  have ha : ContDiff ℝ 1 a := (R⁻¹ • ContinuousLinearMap.id ℝ E3).contDiff
  have hc : ContDiff ℝ 1 v := hψ.comp ha
  have hsupp (x) (hx : x ∈ tsupport v) : a x ∈ Ω ∩ X ⁻¹' O :=
    hsub (tsupport_comp_subset_preimage (f := a) ψ ha.continuous hx)
  have he' (x) : R • a x = x := smul_inv_smul₀ hR.ne' _
  have hx : tsupport v ⊆ O := by
    intro x h
    exact he' x ▸ (show R • a x ∈ O from (hsupp x h).2)
  obtain ⟨hi,hz⟩ := ht v hc hx
  have hu : (fun y => v (R • y)) = ψ := by
    funext y
    simp only [v,a,Function.comp_apply,inv_smul_smul₀ hR.ne']
  refine (band_curl_scale_change (g := higherTestDensity V 1 (fun y => R^2 * d (R • y))
      0 Z 0 ψ) hR (A := V) (fun _ h => h.1) (measurableSet_gap_surface hs) hi ?_ ?_).imp
    id (fun e => e.trans hz)
  · intro x hx' hn
    apply higher_test_vanish
    intro h
    exact hn ⟨a x,⟨by change R • a x ∈ S; rwa [he'],(hsupp x h).1⟩,he' x⟩
  filter_upwards [ae_restrict_mem (measurableSet_gap_surface hv)] with y hy
  have hg := (band_curl_scale_gradient hs hR hv hy).2.1 v
    (hc.differentiable one_ne_zero _).differentiableWithinAt
  have hm : v (R • y) = ψ y := congrFun hu y
  rw [hu] at hg
  simp only [higherTestDensity,Real.rpow_zero,one_mul,zero_mul,zero_smul,zero_add,hg,
    he _ hy,real_inner_smul_left,real_inner_smul_right,hm]
  ring

private theorem band_curl_scale_l1 (hR : 0 < R) {A B : Set E3}
    (ha : MeasurableSet A) (h : MapsTo X A B) {d : E3 → ℝ} (hi : IntegrableOn d B μ) :
    IntegrableOn (fun y => R^2 * d (R • y)) A μ := by
  have hx : MeasurableEmbedding X := (Homeomorph.smulOfNeZero R hR.ne').measurableEmbedding
  exact (band_curl_scale_change hR (A := A) (B := X '' A) (mapsTo_image X A)
    (hx.measurableSet_image' ha) (hi.mono_set h.image_subset)
    (fun _ hy hn => (hn hy).elim) (Eventually.of_forall fun _ => rfl)).1

private theorem band_curl_scale_div_test (hs : embedded_surface S) (hR : 0 < R)
    (hv : embedded_surface V) (hh : ∀ x z (t : ℝ), F x (t • z) = |t| * F x z)
    {d : E3 → ℝ} {B : Set E3} (ht : higherLocalTest S B 1 d 0 (bandHeightFlux F S Y) 0) :
    let J := fun y : E3 => F ((0:E3) + R • y)
    let Z := fun y : E3 => R • Y (R • y)
    higherLocalTest V (Ω ∩ X ⁻¹' B) 1 (fun y => R^2 * d (R • y)) 0 (bandHeightFlux J V Z) 0 := by
  intro J Z
  apply band_curl_scale_test hs hR hv ht
  intro y hy
  have h := ((band_curl_scale_gradient hs hR hv hy).2.2 F (hh _)).1
  change joP J (y,gapBaseNormal V y y) = _ at h
  simp only [bandHeightFlux,Z,h,map_smul,smul_neg]

private theorem band_curl_scale_rot_test (hs : embedded_surface S) (hR : 0 < R)
    (hv : embedded_surface V) {b : E3 → ℝ} {n : E3 → E3} {B : Set E3}
    (ht : higherLocalTest S B 1 b 0 (bandCurlFlux n Y) 0) :
    let Z := fun y : E3 => R • Y (R • y)
    higherLocalTest V (Ω ∩ X ⁻¹' B) 1 (fun y => R^2 * b (R • y)) 0
      (bandCurlFlux (n ∘ X) Z) 0 := by
  intro Z
  apply band_curl_scale_test hs hR hv ht
  intro y _
  simp only [bandCurlFlux,Z,Function.comp_apply,← tubeCrossL_apply,map_smul,smul_neg]

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)})

private theorem band_curl_scale_prepare (hp : proper_in S P₀)
    {x : E3} (hx : x ∈ S) {P Q : Set E3} (hP : IsOpen P) (hQ : IsOpen Q)
    (hcP : x ∈ P) (hcQ : x ∈ Q) (hI : S ∩ P ⊆ I) {d : E3 → ℝ}
    (hi : ∀ A ⊆ I, IsCompact A → IntegrableOn d A μ) :
    ∃ B, IsOpen B ∧ x ∈ B ∧ B ⊆ P ∧ B ⊆ Q ∧ S ∩ B ⊆ I ∧ IntegrableOn d (S ∩ B) μ := by
  have h₀ : IsOpen P₀ := isOpen_ball.sdiff isClosed_singleton
  obtain ⟨r,hr,hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (((hP.inter hQ).inter h₀).mem_nhds (show x ∈ (P ∩ Q) ∩ P₀ from ⟨⟨hcP,hcQ⟩,hp.1 hx⟩))
  let B := ball (x) r
  let K := S ∩ closedBall (x) r
  have hk : IsCompact K := hp.isCompact_inter (isCompact_closedBall _ _) (fun _ h => (hB h).2)
  have hu : K ⊆ I := fun _ h => hI ⟨h.1,(hB h.2).1.1⟩
  have hPQ : B ⊆ P ∩ Q := fun _ h => (hB (ball_subset_closedBall h)).1
  have hs : S ∩ B ⊆ K := fun _ h => ⟨h.1,ball_subset_closedBall h.2⟩
  exact ⟨B,isOpen_ball,mem_ball_self hr,hPQ.trans inter_subset_left,
    hPQ.trans inter_subset_right,hs.trans hu,(hi K hu hk).mono_set hs⟩

private theorem band_curl_scale_normal (hs : embedded_surface S) (hR : 0 < R)
    (hv : embedded_surface V) {n : E3 → E3} {y : E3} (hy : y ∈ V)
    (hc : ContDiffAt ℝ 1 n (R • y))
    (hn : gapBaseNormal S (R • y) (R • y) = n (R • y) ∨
      gapBaseNormal S (R • y) (R • y) = -n (R • y)) :
    ContDiffAt ℝ 1 (n ∘ X) y ∧
      (gapBaseNormal V y y = n (R • y) ∨ gapBaseNormal V y y = -n (R • y)) := by
  have hX : ContDiff ℝ 1 X := (R • ContinuousLinearMap.id ℝ E3).contDiff
  refine ⟨hc.comp y hX.contDiffAt,?_⟩
  rcases (band_curl_scale_gradient hs hR hv hy).1 with h|h
  · rw [h]; exact hn
  rw [h]
  rcases hn with ha|ha
  · exact Or.inr (congrArg Neg.neg ha)
  exact Or.inl ((congrArg Neg.neg ha).trans (neg_neg _))

theorem band_curl_scale_local (hs : embedded_surface S) (hp : proper_in S P₀)
    (hR : 0 < R) (hv : embedded_surface V)
    (hh : ∀ x z (t : ℝ), F x (t • z) = |t| * F x z) {d E : E3 → ℝ}
    (hd : ∀ c ∈ I, ∃ O : Set E3, IsOpen O ∧ c ∈ O ∧ S ∩ O ⊆ I ∧
        higherLocalTest S O 1 d 0 (bandHeightFlux F S Y) 0)
    (hi : ∀ A ⊆ I, IsCompact A → IntegrableOn d A μ)
    (hE : ∀ c ∈ I, ∃ (n : E3 → E3) (O : Set E3) (b : E3 → ℝ),
      IsOpen O ∧ c ∈ O ∧ S ∩ O ⊆ I ∧
      (∀ x ∈ S ∩ O, ContDiffAt ℝ 1 n x ∧
        (gapBaseNormal S x x = n x ∨ gapBaseNormal S x x = -n x)) ∧
      IntegrableOn b (S ∩ O) μ ∧ higherLocalTest S O 1 b 0 (bandCurlFlux n Y) 0 ∧
      ∀ᵐ x ∂(μ).restrict (S ∩ O), E x = |b x|) :
    let D := V ∩ X ⁻¹' I
    let J := fun y : E3 => F ((0:E3) + R • y)
    let Z := fun y : E3 => R • Y (R • y)
    let d' := fun y : E3 => R^2 * d (R • y)
    ∀ c ∈ D, ∃ (m : E3 → E3) (O : Set E3) (b : E3 → ℝ),
      IsOpen O ∧ c ∈ O ∧ V ∩ O ⊆ D ∧
      (∀ y ∈ V ∩ O, ContDiffAt ℝ 1 m y ∧
        (gapBaseNormal V y y = m y ∨ gapBaseNormal V y y = -m y)) ∧
      IntegrableOn d' (V ∩ O) μ ∧ IntegrableOn b (V ∩ O) μ ∧
      higherLocalTest V O 1 d' 0 (bandHeightFlux J V Z) 0 ∧
      higherLocalTest V O 1 b 0 (bandCurlFlux m Z) 0 ∧
      ∀ᵐ y ∂(μ).restrict (V ∩ O), R^2 * E (R • y) = |b y| := by
  intro D J Z d' c hc
  obtain ⟨P,hP,hcP,hI,hdiv⟩ := hd _ hc.2
  obtain ⟨n,Q,b,hQ,hcQ,_,hn,hb,hcurl,he⟩ := hE _ hc.2
  obtain ⟨B,hB,hcB,hBP,hBQ,hBI,hid⟩ :=
    band_curl_scale_prepare hp hc.1.1 hP hQ hcP hcQ hI hi
  let O := Ω ∩ X ⁻¹' B
  have ho : IsOpen O := (isOpen_Ioo.preimage continuous_norm).inter
    (hB.preimage (continuous_id.const_smul R))
  have hme := (measurableSet_gap_surface hv).inter ho.measurableSet
  have hK : MapsTo X (V ∩ O) (S ∩ B) := fun _ h => ⟨h.1.1,h.2.2⟩
  have hq : MapsTo X (V ∩ O) (S ∩ Q) := fun _ h => ⟨h.1.1,hBQ h.2.2⟩
  refine ⟨n ∘ X,O,fun y => R^2 * b (R • y),ho,⟨hc.1.2,hcB⟩,
    fun _ h => ⟨h.1,hBI (hK h)⟩,?_,band_curl_scale_l1 hR hme hK hid,
    band_curl_scale_l1 hR hme hq hb,band_curl_scale_div_test hs hR hv hh (hdiv.mono hBP),
    band_curl_scale_rot_test hs hR hv (hcurl.mono hBQ),?_⟩
  · intro y hy
    exact band_curl_scale_normal hs hR hv hy.1 (hn _ (hq hy)).1 (hn _ (hq hy)).2
  filter_upwards [band_curl_scale_ae hR hq he] with y hy
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),hy]

end RemovableSingularityLean.Weights
