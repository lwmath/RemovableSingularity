/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCellIntegrableBulk
public import RemovableSingularityLean.Weights.BandMomentCellIntegrableMeasurable
public import RemovableSingularityLean.Weights.BandMomentCellWeak
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# Integrability in the first discontinuous test

§7. Apply the physical weak equation to the original
squared test. On the common active set the selected diagonal energies
give every mixed term, including the one with the adjusted slope.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "μ" => surfaceMeasure E3
local notation "Q" => ℝ × ℝ
local notation "U" => ball (0:E3) 1


private theorem band_moment_cell_integrable_square {S : Set E3} {f : E3 → ℝ}
    (hf : LocallyLipschitzOn S f) : LocallyLipschitzOn S (fun x => f x^2) := by
  intro x hx
  obtain ⟨_,V,hv,hv'⟩ := hf hx
  have hc : ContDiff ℝ 1 (fun t : ℝ => t^2) := contDiff_id.pow 2
  obtain ⟨_,W,hw,hw'⟩ := (hc.contDiffAt (x := f x)).exists_lipschitzOnWith
  exact ⟨_,V ∩ f ⁻¹' W,inter_mem hv (hf.continuousOn x hx hw),
    hw'.comp (hv'.mono inter_subset_left) (fun _ h => h.2)⟩

theorem band_moment_cell_integrable {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hF : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}
    (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hK : K ⊆ ball (0:E3) (1/4)) (hsel : FluxTurnSelection S V K H d k P A T)
    {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hlow : ∀ x, x ≤ -1 → φ x = 0)
    (hhigh : ∀ x, 0 ≤ x → φ x = 1) {η : ℝ} (hη : 0 < η) (t : ℝ) (θ : ℝ)
    {D : Set E3} {χ W : E3 → ℝ} {Y : E3 → E3} {D₀ A₀ q u r₁ : E3 → ℝ} {L : ℝ}
    (hL : 0 < L) (hx : ∀ x ∈ S, 0 < ‖x‖) (hD : D ⊆ S) (hm : MeasurableSet D)
    (hχ : LocallyLipschitzOn S χ) (hw : LocallyLipschitzOn S W)
    (hW : ∀ x ∈ S, χ x ≠ 0 → 0 < W x) :
    let Y₀ := fun x => fluxIntrinsicTensor F S x (Y x)
    let Y₁ := fun x => svAreaFactor • Y₀ x
    let s := fluxRadius S P d k
    let r := fluxAdjustedRadius F S P d k
    let ψ := bandPsi φ η t
    let b := bandMomentSlope φ η t
    let ρ := fun x => ψ (r x) / ψ (s x)
    let T' := fun x => joP F (x,gapBaseNormal S x x)
    let G := gapBaseGradient S (fun y => log (r y))
    let Z := fun x => ‖x‖⁻¹ • bandZ S W θ x
    let f := fun x => χ x * √(W x * ψ (s x))
    let H₀ := fun x => (2*√(W x * ψ (s x))) • gapBaseGradient S χ x +
      (θ*f x) • (‖x‖⁻¹ • bandR S x)
    let U₁ := fun x => ρ x*(f x^2*A₀ x + f x^2*(q x+u x+r₁ x))
    let W₁ := fun x => ρ x*(f x^2*T' x (Y x) (Z x - b (r x) • G x) +
      f x*T' x (Y x) (H₀ x))
    let X := fun x => b (s x) • G x
    let V₁ := fun x => f x^2*T' x (Y x) (Z x - X x)
    let H₁ := fun x => if f x = 0 then 0 else T' x (H₀ x) (H₀ x)
    let D₁ := fun x => b (s x) • fluxIntrinsicTensor F S x (G x)
    let X₀ := fun x => f x^2 * ⟪D₁ x,X x⟫
    let Yp := fun x => f x^2 * ⟪D₁ x,Z x⟫
    let Zp := fun x => f x^2 * ⟪fluxIntrinsicTensor F S x (Z x),Z x⟫
    (∀ x ∈ S ∩ V, 0 < r x ∧ s x / L ≤ r x ∧ r x ≤ s x * L) →
    LocallyLipschitzOn S f → (∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) →
    (∀ x ∈ S, x ∉ D → f =ᶠ[𝓝[S] x] fun _ => 0) →
    ContinuousOn Z {x ∈ S | f x ≠ 0} → ContinuousOn Y₁ D →
    (∀ ψ : E3 → ℝ, (∃ L, LipschitzOnWith L ψ D) → HasCompactSupport (D.domRestrict ψ) →
      let u := fun x => ψ x * (-D₀ x)
      let v := fun x => ⟪Y₀ x,gapBaseGradient S ψ x⟫
      IntegrableOn u D μ ∧ IntegrableOn v D μ ∧ (∫ x in D, u x ∂μ) = (∫ x in D, v x ∂μ) ∧
        ∀ᵐ x ∂(μ).restrict D, DifferentiableWithinAt ℝ ψ S x) →
    (∀ x ∈ D, (∀ v, 0 ≤ T' x v v) ∧ (∀ v, T' x v (Y x) = T' x (Y x) v) ∧
      T' x (Y x) (Y x) ≤ A₀ x) →
    (∀ᵐ x ∂(μ).restrict S, f x ≠ 0 → DifferentiableWithinAt ℝ (fun y => log (r y)) S x) →
    (∀ᵐ x ∂(μ).restrict S, f x ≠ 0 → -D₀ x = A₀ x + q x + u x + r₁ x) →
    IntegrableOn (fun x => f x^2 * A₀ x) S μ →
    IntegrableOn X₀ S μ → IntegrableOn Yp S μ → IntegrableOn Zp S μ → IntegrableOn H₁ S μ →
      IntegrableOn (fun x => f x^2 * T' x (X x) (X x)) S μ ∧
      IntegrableOn (fun x => f x^2 * T' x (Z x) (Z x)) S μ ∧
      IntegrableOn (fun x => f x^2 * T' x (X x) (Z x)) S μ ∧
      IntegrableOn U₁ S μ ∧ IntegrableOn W₁ S μ ∧ IntegrableOn V₁ S μ := by
  intro Y₀ Y₁ s r ψ b ρ T' G Z f H₀ U₁ W₁ X V₁ H₁ D₁ X₀ Yp Zp hbound hf hbuf hz hZ hy hweak
    hp hr hdiv hiA hiX hiY hiZ hiH
  have hxz (x : E3) (v : E3) : ⟪D₁ x,v⟫ = T' x (X x) v := by
    rw [show D₁ x = b (s x) • fluxIntrinsicTensor F S x (G x) from rfl,real_inner_smul_left,
      fluxIntrinsicTensor,fluxTensor,InnerProductSpace.toDual_symm_apply]
    change _ = joP F (x,gapBaseNormal S x x) (b (s x) • G x) v
    rw [map_smul,smul_apply,smul_eq_mul]
  have hiX' : IntegrableOn (fun x => f x^2 * T' x (X x) (X x)) S μ := by
    simpa only [X₀,hxz] using hiX
  have hiZ' : IntegrableOn (fun x => f x^2 * T' x (Z x) (Z x)) S μ := by
    simpa only [Zp,fluxIntrinsicTensor,fluxTensor,InnerProductSpace.toDual_symm_apply,T'] using hiZ
  refine ⟨hiX',hiZ',?_,?_⟩
  · simpa only [Yp,hxz] using hiY
  have hmarg (x) (hx' : x ∈ S) (hn : f x ≠ 0) : closedBall x (13/4*d) ⊆ V :=
    (closedBall_subset_closedBall (by linarith only [hd])).trans (hbuf x hx' hn)
  have hc' (x) (hx' : x ∈ S) (hn : f x ≠ 0) :=
    hbound x ⟨hx',hbuf x hx' hn (mem_closedBall_self (by linarith only [hd]))⟩
  have hiD : IntegrableOn (fun x => f x^2 * (-D₀ x)) S μ := by
    refine (band_moment_cell_weak hs hsel hD hm (band_moment_cell_integrable_square hf)
      ?_ ?_ (Y := Y₀) (b := fun x => -D₀ x) hweak).1
    · exact fun x h hn => hmarg x h (fun he => hn (by simp [he]))
    intro x h hn
    filter_upwards [hz x h hn] with y he
    simp [he]
  obtain ⟨B,hB,hsub,hfull,hs₀,hs',hr',hg⟩ := band_moment_cell_integrable_set hl hh hF hell
    hs hd hk hK hsel hf.continuousOn hbuf (fun x h hn => (hc' x h hn).1) hr
  have hBS : B ⊆ S := fun _ h => (hsub h).1
  have hBD : B ⊆ D := fun x h => by
    by_contra hn
    exact (hsub h).2 ((hz x (hBS h) hn).self_of_nhdsWithin (hBS h))
  have hiH' : IntegrableOn (fun x => T' x (H₀ x) (H₀ x)) B μ := by
    refine (hiH.mono_set hBS).congr_fun ?_ hB
    exact fun x h => ite_eq_right (hsub h).2
  have hχ' (x) (h : x ∈ S) (hn : χ x ≠ 0) : closedBall x (13/4*d) ⊆ V :=
    hmarg x h (mul_ne_zero hn (sqrt_pos_of_pos (mul_pos (hW x h hn)
      (show 0 < ψ (s x) from exp_pos _))).ne')
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,htest⟩ := hsel
  obtain ⟨_,_,hlip,hcomp,_⟩ := htest hχ hχ'
  have hf' := hf.continuousOn.mono hBS
  have hH := band_moment_cell_integrable_cut hs hB hBS (fun x h => hx x (hBS h)) hlip hcomp
    (hw.continuousOn.mono hBS) hf' hs' hs₀ hc η t θ
  have hdiv' : ∀ᵐ x ∂(μ).restrict B, -D₀ x = A₀ x + q x + u x + r₁ x := by
    filter_upwards [ae_restrict_mem hB,ae_restrict_of_ae_restrict_of_subset hBS hdiv] with x h he
    exact he (hsub h).2
  obtain ⟨hiU,hiW,hiV⟩ := band_moment_cell_integrable_bulk hc hmon hlow hhigh hη t hL
    hB hs' hr' hs₀ (fun x h => hc' x (hBS h) (hsub h).2) hf' (hy.mono hBD) (hZ.mono hsub)
    hg hH hdiv' (fun x h => hp x (hBD h)) (hiD.mono_set hBS) (hiA.mono_set hBS)
    (hiZ'.mono_set hBS) (hiX'.mono_set hBS) hiH'
  have extend {v : E3 → ℝ} (hi : IntegrableOn v B μ) (hv : ∀ x, f x = 0 → v x = 0) :
      IntegrableOn v S μ := by
    refine ((integrable_indicator_iff hB).mpr hi).integrableOn.congr ?_
    filter_upwards [hfull] with x h
    by_cases hn : f x = 0
    · by_cases h' : x ∈ B <;> simp [h',hv x hn]
    exact indicator_of_mem (h hn) _
  exact ⟨extend (v := U₁) hiU (by intro x h; simp [U₁,h]),
    extend (v := W₁) hiW (by intro x h; simp [W₁,h]),
    extend (v := V₁) hiV (by intro x h; simp [V₁,h])⟩

end RemovableSingularityLean.Weights
