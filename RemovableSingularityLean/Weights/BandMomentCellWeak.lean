/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCellLip
public import RemovableSingularityLean.Weights.BandMomentCellProfile
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# Testing the local divergence identity on each truncated cell sum

§7. The test includes the continuous square on the
whole surface. The scalar correction has compact support away from
terminal ties. All functions are tested on the same local domain.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology LocalGeometry OneSidedCurvature IntrinsicFlux
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "Q" => ℝ × ℝ
local notation "I" => Icc (-π) π
local notation "Θ" => Ioc (-π) π
local notation "R" => cappedRadius

variable {S W V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

local notation "μ" => surfaceMeasure E3

private theorem band_moment_cell_product {f z : E3 → ℝ}
    (hf : LocallyLipschitzOn S f) (hz : LocallyLipschitzOn S z) :
    LocallyLipschitzOn S (fun x => f x^2 * (1 + z x)) := by
  intro x hx
  obtain ⟨_,U,hu,h₁⟩ := hf hx
  obtain ⟨_,V,hv,h₂⟩ := hz hx
  let y := fun x => (f x,z x)
  let F := fun v : Q => v.1^2 * (1+v.2)
  have hc : ContDiff ℝ 1 F := (contDiff_fst.pow 2).mul (contDiff_const.add contDiff_snd)
  obtain ⟨_,Y,hy,h₃⟩ := (hc.contDiffAt (x := y x)).exists_lipschitzOnWith
  have ht : ContinuousWithinAt y S x := (hf.continuousOn x hx).prodMk_nhds (hz.continuousOn x hx)
  have h₄ := (h₁.mono (show U ∩ V ⊆ U from inter_subset_left)).prodMk
    (h₂.mono (show U ∩ V ⊆ V from inter_subset_right))
  exact ⟨_,(U ∩ V) ∩ y ⁻¹' Y,inter_mem (inter_mem hu hv) (ht hy),
    h₃.comp (h₄.mono inter_subset_left) (fun _ h => h.2)⟩

private theorem band_moment_cell_extend_integral {D : Set E3} {g : E3 → ℝ}
    (hs : MeasurableSet S) (hm : MeasurableSet D)
    (hi : IntegrableOn g D μ) (hz : ∀ x ∈ S \ D, g x = 0) :
    IntegrableOn g S μ := by
  refine ((integrable_indicator_iff hm).mpr hi).integrableOn.congr_fun ?_ hs
  intro x hx
  by_cases h : x ∈ D
  · exact indicator_of_mem h _
  exact (indicator_of_notMem h _).trans (hz x ⟨hx,h⟩).symm

theorem band_moment_cell_weak (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {D : Set E3} (hD : D ⊆ S) (hm : MeasurableSet D)
    {g : E3 → ℝ} (hg : LocallyLipschitzOn S g)
    (hbuf : ∀ x ∈ S, g x ≠ 0 → closedBall x (13/4*d) ⊆ V)
    (hz : ∀ x ∈ S, x ∉ D → g =ᶠ[𝓝[S] x] fun _ => 0)
    {Y : E3 → E3} {b : E3 → ℝ}
    (hw : ∀ ψ : E3 → ℝ, (∃ L, LipschitzOnWith L ψ D) → HasCompactSupport (D.domRestrict ψ) →
      let u := fun x => ψ x * b x
      let v := fun x => ⟪Y x,gapBaseGradient S ψ x⟫
      IntegrableOn u D μ ∧ IntegrableOn v D μ ∧ (∫ x in D, u x ∂μ) = (∫ x in D, v x ∂μ) ∧
        ∀ᵐ x ∂(μ).restrict D, DifferentiableWithinAt ℝ ψ S x) :
    let u := fun x => g x * b x
    let v := fun x => ⟪Y x,gapBaseGradient S g x⟫
    IntegrableOn u S μ ∧ IntegrableOn v S μ ∧ (∫ x in S, u x ∂μ) = (∫ x in S, v x ∂μ) := by
  intro u v
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,htest⟩ := hsel
  obtain ⟨_,_,⟨L,hL⟩,_,hc,_,hsub,_⟩ := htest hg hbuf
  let C := closure {x ∈ S | g x ≠ 0}
  have hCD : C ⊆ D := by
    intro x hx
    by_contra hn
    obtain ⟨U,ho,hxU,hU⟩ := mem_nhdsWithin.mp (hz x (hsub hx).1 hn)
    obtain ⟨y,hy,hy',hne⟩ := mem_closure_iff.mp hx U ho hxU
    exact hne (hU ⟨hy,hy'⟩)
  have hk : HasCompactSupport (D.domRestrict g) := by
    have hc' : IsCompact ((Subtype.val : D → E3) ⁻¹' C) := by
      rw [Subtype.isCompact_iff,image_preimage_eq_of_subset]
      · exact hc
      exact fun x hx => ⟨⟨x,hCD hx⟩,rfl⟩
    exact HasCompactSupport.of_support_subset_isCompact hc' fun x hx =>
      subset_closure (show x.val ∈ {y ∈ S | g y ≠ 0} from ⟨hD x.property,hx⟩)
  obtain ⟨hi,hj,he,_⟩ := hw g ⟨L,hL.mono hD⟩ hk
  have hz₁ (x) (hx : x ∈ S \ D) : u x = 0 := by
    unfold u
    rw [(hz x hx.1 hx.2).self_of_nhdsWithin hx.1,zero_mul]
  have hz₂ (x) (hx : x ∈ S \ D) : v x = 0 := by
    simp only [v,gapBaseGradient,gapTangentialGradient,gradientWithin,
      (hz x hx.1 hx.2).fderivWithin_eq_of_mem hx.1,fderivWithin_const_apply,
      map_zero,inner_zero_right,zero_smul,sub_zero]
  have hS := measurableSet_gap_surface hs
  exact ⟨band_moment_cell_extend_integral hS hm hi hz₁,band_moment_cell_extend_integral hS hm hj hz₂,
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hD hz₁).trans
      (he.trans (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hD hz₂).symm)⟩

theorem band_moment_cell_sequence {F : E3 → E3 → ℝ} {a : ℝ} (ha : 0 < a)
    (hh : ∀ y ∈ ball (0:E3) 1, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hF : ∀ y ∈ ball (0:E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ ball (0:E3) 1, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      a * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    (hs : embedded_surface S) (hp : proper_in S W) (ho : IsOpen W)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    (hd' : d ≤ 1/8) (hK : K ⊆ ball (0:E3) (1/4)) {G : ℝ}
    (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0:E3) (1/2) → massGauss S x ≤ G)
    {D : Set E3} (hD : D ⊆ S) (hm : MeasurableSet D)
    {f : E3 → ℝ} (hf : LocallyLipschitzOn S f)
    (hbuf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V)
    (hz : ∀ x ∈ S, x ∉ D → f =ᶠ[𝓝[S] x] fun _ => 0)
    {Y : E3 → E3} {b : E3 → ℝ}
    (hw : ∀ ψ : E3 → ℝ, (∃ L, LipschitzOnWith L ψ D) → HasCompactSupport (D.domRestrict ψ) →
      let u := fun x => ψ x * b x
      let v := fun x => ⟪Y x,gapBaseGradient S ψ x⟫
      IntegrableOn u D μ ∧ IntegrableOn v D μ ∧ (∫ x in D, u x ∂μ) = (∫ x in D, v x ∂μ) ∧
        ∀ᵐ x ∂(μ).restrict D, DifferentiableWithinAt ℝ ψ S x)
    {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) (η t : ℝ) :
    let ψ := bandPsi φ η t
    let s := fluxRadius S P d k
    let r := fluxAdjustedRadius F S P d k
    let z := fun x => ψ (r x) / ψ (s x) - 1
    let test := fun g : E3 → ℝ =>
      let u := fun x => g x * b x
      let v := fun x => ⟪Y x,gapBaseGradient S g x⟫
      IntegrableOn u S μ ∧ IntegrableOn v S μ ∧ (∫ x in S, u x ∂μ) = (∫ x in S, v x ∂μ)
    test (fun x => f x^2) ∧ ∃ u : ℕ → E3 → ℝ, ∀ n,
      (∀ x, u n x ∈ Icc (0:ℝ) 1) ∧ LocallyLipschitzOn S (u n) ∧
      (∀ p ∈ fluxContributing S P V d k, ∀ θ ∈ Θ, ∀ v ∈ Ioo 0 (T p θ),
        u n (A p (v,θ)).1 = bandMomentTaper (k * R S d p / 20) n (T p θ) v) ∧
      test (fun x => f x^2 * (1 + u n x * z x)) := by
  intro ψ s r z test
  have ht (w : E3 → ℝ) (hw' : LocallyLipschitzOn S w) :
      test (fun x => f x^2 * (1 + w x)) := by
    refine band_moment_cell_weak hs hsel hD hm (band_moment_cell_product hf hw') ?_ ?_ hw
    · intro x hx hn
      have hn' : f x ≠ 0 := fun h => hn (by simp [h])
      exact (closedBall_subset_closedBall (by linarith only [hd])).trans (hbuf x hx hn')
    intro x hx hn
    filter_upwards [hz x hx hn] with y hy
    simp [hy]
  constructor
  · have h₀ : LocallyLipschitzOn S (fun _ => (0:ℝ)) :=
      (LipschitzWith.const _).locallyLipschitz.locallyLipschitzOn
    simpa only [add_zero,mul_one] using ht _ h₀
  choose u hu hv he using fun n => band_moment_taper_data hs hp ho hd hk hsel n
  refine ⟨u,fun n => ⟨hu n,?_,he n,ht _ ?_⟩⟩
  · have h₁ := band_moment_cell_lip hs hp ho hd hk hsel hd' hK hG hsmall hGauss (hv n)
      (he n) (Z := fun _ => 1) (fun _ _ => ⟨_,contDiffAt_const,EventuallyEq.rfl⟩)
    simpa only [mul_one] using h₁
  exact band_moment_cell_lip hs hp ho hd hk hsel hd' hK hG hsmall hGauss (hv n)
    (he n) (band_moment_cell_profile ha hh hF hell hs hd hk hK hsel hc η t)

end RemovableSingularityLean.Weights
