/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentDerivativePoint
public import RemovableSingularityLean.Weights.BandMomentDerivativeWeight
public import RemovableSingularityLean.Weights.BandMomentDerivativeIntegral
import RemovableSingularityLean.LocalGeometry.JOEstimates
import Mathlib.Tactic.Positivity

/-!
# Weighted derivative estimate on one scaled annulus

§7. Use the same approximations in the div-curl bound
and on the polar slices. All coefficients in front of the integrals
are fixed before choosing the annulus or the test.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux
open MeasureTheory Topology InnerProductSpace Real
open scoped ContDiff ENNReal RealInnerProductSpace

local notation "μ" => surfaceMeasure E3

theorem band_moment_derivative_annulus {ν K : ℝ} (hν : 0 < ν) (hK : 0 < K) (B : ℝ) :
    ∃ C U V₀ : ℝ, 0 < C ∧ 0 ≤ U ∧ 0 ≤ V₀ ∧
    ∀ {S V W O P : Set E3} {H d k : ℝ} {F : E3 → E3 → ℝ}
      {A : E3 → ℝ × ℝ → E3 × E3} {T : E3 → ℝ → ℝ}
      {N Y Y₀ : E3 → E3} {L M : Fin 3 → E3 → E3} {d' E f a : E3 → ℝ},
    embedded_surface S → IsOpen O → proper_in S O →
    S ⊆ closedBall (0:E3) 1 → μ S < ⊤ →
    FluxTurnSelection S V W H d k P A T →
    ContinuousOn N S → (∀ x ∈ S, euclideanUnitNormal S x (N x)) →
    (∀ x ∈ S, ∀ z (c : ℝ), F x (c • z) = |c| * F x z) →
    (∀ x ∈ S, ∀ n : E3, ‖n‖ = 1 → ContDiffAt ℝ 3 (Function.uncurry F) (x,n)) →
    (∃ K, LipschitzOnWith K f S) → HasCompactSupport (S.domRestrict f) →
    let D := {x ∈ S | f x ≠ 0}
    let s := fluxRadius S P d k
    (∀ x ∈ D, ∀ n : E3, ‖n‖ = 1 →
      (∀ w : E3, ⟪n,w⟫ = 0 → ν * ‖w‖^2 ≤ joP F (x,n) w w) ∧
      ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n)‖ ≤ K ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ K) →
    (∀ x ∈ S, ⟪N x,Y x⟫ = 0) →
    (∀ x ∈ D, let n := gapBaseNormal S x x
      ⟪n,Y x⟫ = 0 ∧ joP F (x,n) (Y x) (Y x) ≤ a x ∧ s x * ‖Y x‖ ≤ B) →
    D ⊆ S ∩ V → (∀ x ∈ D, Y₀ =ᶠ[𝓝[S] x] Y) →
    (∀ x ∈ D, ∃ (m : E3 → E3) (O : Set E3) (b : E3 → ℝ),
      IsOpen O ∧ x ∈ O ∧
      (∀ y ∈ S ∩ O, ContDiffAt ℝ 1 m y ∧
        (gapBaseNormal S y y = m y ∨ gapBaseNormal S y y = -m y)) ∧
      IntegrableOn d' (S ∩ O) μ ∧ IntegrableOn b (S ∩ O) μ ∧
      higherLocalTest S O 1 d' 0 (bandHeightFlux F S Y₀) 0 ∧
      higherLocalTest S O 1 b 0 (bandCurlFlux m Y₀) 0 ∧
      ∀ᵐ y ∂(μ).restrict (S ∩ O), E y = |b y|) →
    let Z := fun x => svAreaFactor • fluxIntrinsicTensor F S x (Y x)
    let approx := fun (V : E3 → E3) (D : Fin 3 → E3 → E3) =>
      ∀ i : Fin 3, ∃ ψ : ℕ → E3 → ℝ, (∀ n, ContDiff ℝ 1 (ψ n)) ∧
        (∀ n, MemLp (gradient (ψ n)) 2 ((μ).restrict S)) ∧ MemLp (D i) 2 ((μ).restrict S) ∧
        Tendsto (fun n => eLpNorm (gradient (ψ n) - D i) 2 ((μ).restrict S)) atTop (𝓝 0) ∧
        (∀ y ∈ S, Tendsto (fun n => ψ n y) atTop (𝓝 (V y i))) ∧
        Tendsto (fun n => eLpNorm (ψ n - fun y => V y i) 2 ((μ).restrict S)) atTop (𝓝 0)
    approx Y L → approx Z M →
    ContinuousOn s (closure D) → ContinuousOn Z (closure D) →
    let A₁ := fun x => f x^2*a x
    let E₁ := fun x => f x^2*(s x^2*((d' x)^2+(E x)^2))
    let W₁ := fluxOrdinaryEnergy S f
    let D₁ := fun x => √(∑ i : Fin 3, ‖svProj (gapBaseNormal S x x) (M i x)‖^2)
    let G := fun x => f x^2*(‖Z x‖^2+s x^2*D₁ x^2)
    IntegrableOn A₁ S μ → IntegrableOn E₁ S μ → IntegrableOn W₁ S μ →
    IntegrableOn G S μ ∧ (∫ x in S, G x ∂μ) ≤
      C*(∫ x in S, E₁ x ∂μ) + U*(∫ x in S, A₁ x ∂μ) + V₀*(∫ x in S, W₁ x ∂μ) := by
  obtain ⟨C,Λ,hC,hΛ,hpnt⟩ := band_moment_derivative_point hν hK
  let J := svAreaFactor*K
  let T₀ := 3*((4*ν^2*K)^2/(2*(ν^3/4)))
  let U := (J^2+C+Λ*T₀*256)/ν
  let V₀ := Λ*T₀*4*B^2
  have ht : 0 ≤ T₀ := by unfold T₀; positivity
  refine ⟨C,U,V₀,hC,by unfold U; positivity,by unfold V₀; positivity,?_⟩
  intro S V W O P H d k F A T N Y Y₀ L M d' E f a hs ho hp hs' hm hsel hc hn hh hf
    hl hk D s hell htan ha hd he hw Z approx hL hM hsc hZ A₁ E₁ W₁ D₁ G hiA hiE hiW
  have hmD : MeasurableSet D := by
    obtain ⟨O',hO',ho'⟩ := continuousOn_iff'.mp hl.choose_spec.continuousOn
      ({0}ᶜ : Set ℝ) isClosed_singleton.isOpen_compl
    change MeasurableSet (S ∩ f ⁻¹' ({0}ᶜ : Set ℝ))
    rw [inter_comm,ho']
    exact hO'.measurableSet.inter (measurableSet_gap_surface hs)
  have he' := hpnt (d' := d') (E := E) (L := L) (M := M) hs ho hp hs' hm hsel hc hn hh hf
    (fun x hx => hell x hx _ (hn _ hx.1).1) htan hd hmD he hw hL hM
  have hy (x) (hx : x ∈ S) (h : f x ≠ 0) : ν * ‖Y x‖^2 ≤ a x :=
    ((hell x ⟨hx,h⟩ _ (norm_gapBaseNormal hs hx)).1 _ (ha x ⟨hx,h⟩).1).trans
      (ha x ⟨hx,h⟩).2.1
  have hz (x) (hx : x ∈ S) (h : f x ≠ 0) : ‖Z x‖^2 ≤ J^2*‖Y x‖^2 := by
    let n := gapBaseNormal S x x
    have hu : ‖n‖ = 1 := norm_gapBaseNormal hs hx
    have hP : ‖joP F (x,n)‖ ≤ K := by
      refine ContinuousLinearMap.opNorm_le_bound _ hK.le fun u =>
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [Real.norm_eq_abs]
      exact joP_bound (hf x hx n hu) (hell x ⟨hx,h⟩ n hu).2.1 u v
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    change ‖svAreaFactor • (toDual ℝ E3).symm (joP F (x,n) (Y x))‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg svAreaFactor_pos.le,LinearIsometryEquiv.norm_map]
    unfold J
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((joP F (x,n)).le_of_opNorm_le hP _) svAreaFactor_pos.le
  obtain ⟨R,hi,h₀,hR⟩ := band_moment_derivative_weight (b := fun x => (d' x)^2+(E x)^2)
    (L' := M) (L := L) hν hK hC hΛ hs ho hp hs' hm hsel hc hn hl hk hd
    (fun x hx h => (ha x ⟨hx,h⟩).2.2) hy hz hL he'
  have hi₀ := (hiE.const_mul C).add (hiA.const_mul U)
  have hi₁ := hi₀.add (hiW.const_mul V₀)
  obtain ⟨hG,hle⟩ := band_moment_derivative_integral (M := M) hs hc hn
    hl.choose_spec.continuousOn hsc hZ (fun i => (hM i).choose_spec.2.2.1)
    (hi₁.add (hi.const_mul Λ)) (hR.mono fun x hx => le_trans
      (le_add_of_nonneg_right (by positivity)) hx)
  refine ⟨hG,hle.trans ?_⟩
  rw [integral_add' hi₁ (hi.const_mul Λ),integral_add' hi₀ (hiW.const_mul V₀),
    integral_add' (hiE.const_mul C) (hiA.const_mul U),integral_const_mul,
    integral_const_mul,integral_const_mul,integral_const_mul,h₀,mul_zero,add_zero]

end RemovableSingularityLean.Weights
