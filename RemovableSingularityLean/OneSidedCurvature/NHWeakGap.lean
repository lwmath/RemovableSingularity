/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapSheetEuler
public import RemovableSingularityLean.LocalGeometry.LogGapChart
public import RemovableSingularityLean.LocalGeometry.LogGapEquation
import RemovableSingularityLean.OneSidedCurvature.NHDensityTaylor
import RemovableSingularityLean.OneSidedCurvature.NHBaseForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The quadratic defect of the normal graph equation

§2 in an orthonormal tangent frame, oriented towards the
other sheet. The negative of the second variation at the base is the
distribution tested on the left. The two error fields depend on the
graph and are fixed before the choice of test.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Metric MeasureTheory Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Frobenius

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "W" => EuclideanSpace ℝ (Fin 3)
local notation "V" => ℝ × E
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ

private theorem nh_flux_split (q : V →L[ℝ] ℝ) :
    let B := -(toDual ℝ E).symm (q.comp (ContinuousLinearMap.inr ℝ ℝ E))
    let c := q (1,0)
    ‖B‖ + |c| ≤ 2*‖q‖ ∧
    ∀ η : V, q η = -⟪B,η.2⟫ + c*η.1 := by
  intro B c
  constructor
  · have hb : ‖B‖ ≤ ‖q‖ := by
      unfold B
      rw [norm_neg,LinearIsometryEquiv.norm_map]
      exact (q.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.norm_inr_le_one ..))
    have hc : |c| ≤ ‖q‖ := by
      simpa only [c,Real.norm_eq_abs,Prod.norm_mk,norm_zero,abs_one,
        max_eq_left zero_le_one,mul_one] using q.le_opNorm (1,0)
    rw [two_mul]
    exact add_le_add hb hc
  intro η
  unfold B c
  rw [inner_neg_left,neg_neg,toDual_symm_apply,ContinuousLinearMap.comp_apply,mul_comm,
    ← smul_eq_mul,← map_smul,← map_add]
  apply congrArg q
  exact Prod.ext (by simp) (by simp)

/-- The nonlinear part of the Euler differential at a prescribed jet. -/
@[expose] noncomputable def nhEulerError (F : V → ℝ) (w : V) : V →L[ℝ] ℝ :=
  D F w - D F 0 - D (D F) 0 w

/-- Tangent coordinates of the flux in the divergence of the error. -/
@[expose] noncomputable def nhErrorFlux (F : V → ℝ) (w : V) : E :=
  -(toDual ℝ E).symm ((nhEulerError F w).comp (ContinuousLinearMap.inr ℝ ℝ E))

/-- The scalar part of the first variation remainder. -/
@[expose] noncomputable def nhErrorSource (F : V → ℝ) (w : V) : ℝ :=
  nhEulerError F w (1,0)

/-- The distributional identity in second-variation form. The chart
assumptions are those of the two-sheet Euler formula, with a uniform
shape bound and a gradient bound at the scale of the height. -/
theorem nh_weak_gap {M K L : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {X n : E → W} {s : Set E} {i : E → E →ₗᵢ[ℝ] W}
      {e : E → E ≃L[ℝ] E} {A : E → Shape} {h : E → ℝ}
      {G : W × W → ℝ} {S T Ω Λ U : Set W} {ε : ℝ},
    stationary (fun y v => G (y,v)) S Ω →
    stationary (fun y v => G (y,v)) T Λ →
    (∀ (y v : W) (r : ℝ), G (y,r • v) = |r| * G (y,v)) →
    IsOpen s → ContDiffOn ℝ 1 X s → ContDiffOn ℝ 1 n s → ContDiffOn ℝ 1 h s →
    (∀ x ∈ s, ‖n x‖ = 1) → (∀ x ∈ s, ∀ v, ⟪n x,i x v⟫ = 0) →
    (∀ x ∈ s, HasFDerivAt X ((i x).toContinuousLinearMap.comp (e x).toContinuousLinearMap) x) →
    (∀ x ∈ s, HasFDerivAt n ((i x).toContinuousLinearMap.comp
      ((Matrix.toEuclideanLin (A x)).toContinuousLinearMap.comp (e x).toContinuousLinearMap)) x) →
    (∀ v, ContinuousOn (fun x => i x v) s) →
    (∀ v, ContinuousOn (fun x => (e x).symm v) s) →
    ContinuousOn A s → MapsTo X s S → MapsTo (fun x => X x + h x • n x) s T →
    (∀ x ∈ s, 0 < h x) → ε ≤ 1/10 →
    (∀ x ∈ s, h x * (1 + ‖A x‖) + ‖gapRaise (e x).symm (D h x)‖ ≤ ε) →
    (∀ x ∈ s, ‖A x‖ ≤ M) → (∀ x ∈ s, ‖gapRaise (e x).symm (D h x)‖ ≤ K*h x) →
    IsOpen U →
    (∀ y ∈ U, ∀ r : W, r ≠ 0 → ContDiffAt ℝ 3 G (y,r)) →
    (∀ y ∈ U, ∀ r : W, ‖r‖ = 1 → ‖D G (y,r)‖ ≤ L ∧
      ‖D (D G) (y,r)‖ ≤ L ∧ ‖iteratedFDeriv ℝ 3 G (y,r)‖ ≤ L) →
    (∀ x ∈ s, closedBall (X x) ε ⊆ U) →
    (∀ x ∈ s, Ω ∈ 𝓝 (X x)) → (∀ x ∈ s, Λ ∈ 𝓝 (X x + h x • n x)) →
    let R := fun x => gapRaise (e x).symm
    let F := gapFrameDensity G X n i A
    let w := gapTestJet R h
    let B := fun x => nhErrorFlux (F x) (w x)
    let c := fun x => nhErrorSource (F x) (w x)
    (∀ x ∈ s, ‖B x‖ + |c x| ≤ C * h x ^ 2) ∧
      ∀ ψ : E → ℝ, HasCompactSupport (s.domRestrict ψ) → ContDiffOn ℝ 1 ψ s →
        let Y := fun x => D (D (F x)) 0 (w x) (gapTestJet R ψ x)
        let Z := fun x => -⟪B x,R x (D ψ x)⟫ + c x * ψ x
        IntegrableOn Y s (gapParamArea X) ∧ IntegrableOn Z s (gapParamArea X) ∧
        -(∫ x in s, Y x ∂gapParamArea X) = (∫ x in s, Z x ∂gapParamArea X) := by
  obtain ⟨J,hJ,hTaylor⟩ := nh_density_taylor hM hL
  refine ⟨2*J*(1+K)^2,by positivity,?_⟩
  intro X n s i e A h G S T Ω Λ U ε hS hT hG hs hX hn hh hunit hi hdX hdn hframe
    he hA hbase hgraph hpos hε hbound hshape hgrad ho hreg hu hmargin hΩ hΛ R F w B c
  have hb (x) (hx : x ∈ s) : h x ≤ ε := by
    linarith only [hbound x hx,norm_nonneg (gapRaise (e x).symm (D h x)),
      mul_nonneg (hpos x hx).le (norm_nonneg (A x))]
  have ha (x) (hx : x ∈ s) : X x ∈ U :=
    hmargin x hx (mem_closedBall_self ((hpos x hx).le.trans (hb x hx)))
  have ht (x) (hx : x ∈ s) : X x + h x • n x ∈ U := by
    apply hmargin x hx
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (hpos x hx).le,hunit x hx,mul_one]
    exact hb x hx
  have heuler := gap_sheet_euler hS hT hG hs hX hn hh hunit hi hdX hdn hframe he hA
    hbase hgraph hpos hε hbound
    (fun x hx v hv => (hreg _ (ha x hx) v hv).of_le (by decide))
    (fun x hx v hv => (hreg _ (ht x hx) v hv).of_le (by decide)) hΩ hΛ
  let q := fun x => D (F x) (w x) - D (F x) 0 - D (D (F x)) 0 (w x)
  constructor
  · intro x hx
    have hF : F x = G ∘ gapJet (X x) (n x) (i x)
        (gapFrameCofactor (A x)) (A x).trace (A x).det := by
      funext p
      rw [Function.comp_apply,gapJet_eq_of_frame]
      rfl
    have hq : ‖q x‖ ≤ J * ‖w x‖^2 := by
      unfold q
      rw [hF]
      exact hTaylor ho (fun y _ r t ht => by rw [hG,abs_of_pos ht]) hreg hu hε
        (X x) (n x) (i x) (A x) (w x) (hmargin x hx) (hunit x hx) (hshape x hx)
        (hpos x hx).le (hbound x hx)
    have hw : ‖w x‖ ≤ (1+K)*h x := by
      change ‖(h x,gapRaise (e x).symm (D h x))‖ ≤ _
      rw [Prod.norm_mk,Real.norm_of_nonneg (hpos x hx).le,add_mul,one_mul]
      exact max_le (le_add_of_nonneg_right (mul_pos hK (hpos x hx)).le)
        ((hgrad x hx).trans (le_add_of_nonneg_left (hpos x hx).le))
    refine (nh_flux_split (q x)).1.trans ?_
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hw 2
    rw [mul_pow] at hsq
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left hsq hJ.le))
      (by norm_num)
  intro ψ hψ hψ' Y Z
  obtain ⟨⟨hm₁,h₁⟩,⟨hm₀,h₀⟩⟩ := heuler ψ hψ hψ'
  have hY : IntegrableOn Y s (gapParamArea X) := nh_base_integrable hs hX hn.continuousOn
    hframe he hA (fun x hx => (hreg _ (ha x hx) _ (norm_ne_zero_iff.mp
      ((hunit x hx).trans_ne one_ne_zero))).of_le (by decide)) hh hψ hψ'
  have hz : Z = gapEulerIntegrand R F w ψ - gapEulerIntegrand R F 0 ψ - Y := by
    funext x
    exact ((nh_flux_split (q x)).2 (gapTestJet R ψ x)).symm
  rw [hz]
  refine ⟨hY,(hm₁.sub hm₀).sub hY,?_⟩
  symm
  refine (integral_sub' (hm₁.sub hm₀) hY).trans ?_
  have hzero := (integral_sub' hm₁ hm₀).trans (show _ = 0 by rw [h₁,h₀,sub_zero])
  rw [hzero,zero_sub]

end RemovableSingularityLean.OneSidedCurvature
