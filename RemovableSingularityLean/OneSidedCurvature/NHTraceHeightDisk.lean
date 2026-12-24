/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.NHTraceStationaryDisk
public import RemovableSingularityLean.OneSidedCurvature.NHTraceOrthogonalDisk
public import RemovableSingularityLean.OneSidedCurvature.NHTraceRemainder
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Jacobi contraction almost everywhere on the base disk

§2. Compute the trace on a single full-measure
subset, using the weak Hessians of the normal and the signed height.
The target normal is differentiated after pulling back to the base.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open RemovableSingularityLean.OneSidedCurvature
open Set Metric MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Frame" => Fin 2 → E3
local notation "D" => fderiv ℝ
variable {r R : ℝ} {p : ℝ≥0∞}
local notation "U" => ball (0 : Plane) r
local notation "K" => closedBall (0 : Plane) r
local notation "μ" => volume.restrict U

variable {N X : Plane → E3} {E : Fin 2 → Plane → E3} {Q : E3 →L[ℝ] Plane}

variable {F : E3 → E3 → ℝ} {M : Plane → E3} {t : Plane → ℝ}
  {Z : Fin 2 → Fin 2 → Plane → ℝ} {H L a s δ σ : ℝ}

/-- Gradient in the orthonormal tangent frame of the graph. -/
@[expose] noncomputable def nhChartGradient (Q : E3 →L[ℝ] Plane) (E : Fin 2 → Plane → E3)
    (t : Plane → ℝ) (x : Plane) : E3 :=
  ∑ i, D t x (Q (E i x)) • E i x

private theorem nh_chart_slope {x : Plane} (t : Plane → ℝ) (hQ : ‖Q‖ ≤ 1)
    (he : Orthonormal ℝ (fun i => E i x)) (ht : ∀ i, ⟪N x,E i x⟫ = 0) :
    let g := nhChartGradient Q E t x
    (∀ i, D t x (Q (E i x)) = ⟪g,E i x⟫) ∧ ⟪N x,g⟫ = 0 ∧ ‖g‖ ≤ 2*‖D t x‖ := by
  intro g
  refine ⟨?_,?_,?_⟩
  · intro i
    simp only [g,nhChartGradient,sum_inner,real_inner_smul_left,orthonormal_iff_ite.mp he,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  · simp only [g,nhChartGradient,inner_sum,real_inner_smul_right,ht,mul_zero,Finset.sum_const_zero]
  have h (i) : ‖D t x (Q (E i x)) • E i x‖ ≤ ‖D t x‖ := by
    rw [norm_smul,he.1,mul_one]
    have hu := Q.le_of_opNorm_le hQ (E i x)
    rw [he.1,one_mul] at hu
    exact ((D t x).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)
  unfold g nhChartGradient
  rw [Fin.sum_univ_two,two_mul]
  exact (norm_add_le ..).trans (add_le_add (h 0) (h 1))

local notation "Y" => (fun x => X x + t x • N x)
local notation "J" => Function.uncurry F
local notation "V" => (fun x i => D N x (Q (E i x)))
local notation "e" => (fun x i => E i x)

/-- A signed height and its weak second derivatives give the Jacobi
estimate for the absolute height. The constants δ and σ measure the
change of the two shape operators and of the third derivative of F. -/
theorem nh_trace_disk {h : Fin 2 → Fin 2 → Plane → E3}
    (hr : r < R) (hp : 1 ≤ p) (hL : 1 ≤ L) (hσ : 0 ≤ σ)
    (hX : ∀ x ∈ ball 0 R, ContDiffAt ℝ 2 X x)
    (hN : ∀ x ∈ ball 0 R, ContDiffAt ℝ 1 N x)
    (hn : ∀ x ∈ ball 0 R, ‖N x‖ = 1)
    (ht : ∀ x ∈ ball 0 R, ∀ v, ⟪N x,D X x v⟫ = 0)
    (hLp : ∀ i j, MemLp (h i j) p μ)
    (hw : ∀ i j, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∫ x in U, ψ x • h i j x) = -(∫ x in U, D ψ x (b j) • D N x (b i)))
    (hQ : ‖Q‖ ≤ 1) (hq : ∀ x ∈ ball 0 R, ∀ v, Q (D X x v) = v)
    (hE : ∀ i, ∀ x ∈ ball 0 R, ContDiffAt ℝ 1 (E i) x)
    (he : ∀ x ∈ ball 0 R, Orthonormal ℝ (e x))
    (hT : ∀ x ∈ ball 0 R, ∀ i, ⟪N x,E i x⟫ = 0)
    (hU : ∀ x ∈ K, ContDiffAt ℝ 1 t x)
    (hZ : ∀ i k, nhWeakDisk r p (b k) (fun x => D t x (b i)) (Z i k))
    (ha : |a| = 1) (hat : ∀ x ∈ U, a*t x = |t x|)
    (hsize : ∀ x ∈ U, |t x| ≤ H*s ∧ 2*‖D t x‖ ≤ L*|t x|)
    (hsmall : 16*L*(H*s) ≤ 1)
    (hM : ∀ x ∈ K, ContDiffAt ℝ 1 M x)
    (hm : ∀ x ∈ U, ‖M x‖ = 1 ∧ 0 ≤ ⟪N x,M x⟫)
    (ho : ∀ x ∈ U, ∀ v, ⟪M x,D Y x v⟫ = 0)
    (hF : ∀ x ∈ U, ∀ᶠ z in 𝓝 (X x), ∀ (v : E3) (r : ℝ), F z (r • v) = |r| * F z v)
    (hF' : ∀ x ∈ U, ∀ (v : E3) (r : ℝ), F (Y x) (r • v) = |r| * F (Y x) v)
    (h₂ : ∀ x ∈ U, ‖D (D J) (X x,N x)‖ ≤ L ∧ ‖D (D J) (Y x,M x)‖ ≤ L)
    (hseg : ∀ x ∈ K, ∀ z ∈ segment ℝ (X x,N x) (Y x,M x),
      ContDiffAt ℝ 3 J z ∧ ‖iteratedFDeriv ℝ 3 J z‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 J z - iteratedFDeriv ℝ 3 J (X x,N x)‖ ≤ σ)
    (hA : ∀ x ∈ U, ∀ i, ‖V x i‖ ≤ L)
    (hs : ∀ x ∈ U, joCurvature F (X x,N x) (e x) (V x) = 0)
    (hs' : ∀ x ∈ U, ∃ (T : E3 →L[ℝ] E3) (f : Frame),
      (∀ v, T (D Y x v) = D M x v) ∧ (∀ v w, ⟪T v,w⟫ = ⟪v,T w⟫) ∧ T (M x) = 0 ∧
      ‖T‖ ≤ L ∧ (∀ i, ‖T (E i x) - V x i‖ ≤ δ) ∧
      Orthonormal ℝ f ∧ (∀ i, ⟪M x,f i⟫ = 0) ∧
      joCurvature F (Y x,M x) f (fun i => T (f i)) = 0) :
    ∀ᵐ x ∂μ,
      let g := nhChartGradient Q E t x
      let B := nhHessianColumn Q E x (fun i => ⟪g,E i x⟫) (nhSlopePartial Q E t Z x)
      |joJacobi F (X x,N x) (e x) (V x) |t x| (a • g) (fun i => a • B i)| ≤
        |t x| * nhTraceRemainder L (H*s) δ σ := by
  have hsub : U ⊆ ball 0 R := ball_subset_ball hr.le
  have hsub' : K ⊆ ball 0 R := closedBall_subset_ball hr
  have hq' (x) (hx : x ∈ U) (i) : D X x (Q (E i x)) = E i x := by
    have hu := hsub hx
    have hi : Function.Injective (D X x) := Function.LeftInverse.injective (hq x hu)
    obtain ⟨v,hv⟩ := (jo_patch_range (hn x hu) hi (ht x hu) _).mp (hT x hu i)
    rw [← hv,hq x hu]
  have hg (x) (hx : x ∈ U) := nh_chart_slope t hQ (he x (hsub hx)) (hT x (hsub hx))
  let g := nhChartGradient Q E t
  have hY (x) (hx : x ∈ U) (i) : D Y x (Q (E i x)) =
      nhLiftColumn (N x) (g x) (e x) (V x) (t x) i := by
    have hd := ((hX x (hsub hx)).differentiableAt (by decide)).hasFDerivAt.fun_add
      (((hU x (ball_subset_closedBall hx)).differentiableAt one_ne_zero).hasFDerivAt.fun_smul
        ((hN x (hsub hx)).differentiableAt one_ne_zero).hasFDerivAt)
    rw [hd.fderiv]
    change D X x (Q (E i x)) + (t x • V x i + D t x (Q (E i x)) • N x) = _
    rw [hq' x hx,(hg x hx).1]
    rfl
  have ho' (x) (hx : x ∈ U) (i) : ⟪M x,nhLiftColumn (N x) (g x) (e x) (V x) (t x) i⟫ = 0 :=
    (hY x hx i) ▸ ho x hx (Q (E i x))
  obtain ⟨dA,hweak,hcy⟩ := nh_trace_columns hr hp hX hN hn ht hLp hw Q hq hE he hT
  have hD := nh_trace_stationary hr hp (fun x hx => (hX x hx).of_le (by decide)) hN hE hn he hT
    (fun x hx => (hseg x hx _ (left_mem_segment ℝ _ _)).1)
    (fun x hx => (hF x hx).self_of_nhds) hweak hs
  have hB := nh_trace_slope_disk hp hZ (fun i x hx => hE i x (hsub' hx)) Q
  have hl := nh_trace_lift_disk (dp := nhSlopePartial Q E t Z) hr hp hN hE hn he hT
    hM hU hweak hB (fun x hx => (hg x hx).1) ho'
  filter_upwards [ae_restrict_mem measurableSet_ball,hcy,hD,hl] with x hx hc hdx hlx
  intro gx B
  obtain ⟨T,f,hTm,hTs,hT₀,hT',hδ,hf,htf,hy⟩ := hs' x hx
  let C := nhShapeColumn Q E x (higherChartShape Q N E x) (dA x)
  have hu := hsub hx
  have hx' := isOpen_ball.mem_nhds hu
  have hN' := (hN x hu).differentiableAt one_ne_zero
  have hv (i) := jo_normal_tangent hN' (eventually_of_mem hx' hn) (Q (E i x))
  have hsV (i j) : ⟪V x i,E j x⟫ = ⟪V x j,E i x⟫ := by
    have h₀ := jo_patch_symm (hX x hu) hN' (eventually_of_mem hx' ht)
      (Q (E i x)) (Q (E j x))
    rw [hq' x hx,hq' x hx] at h₀
    exact h₀
  have h0 := zero_le_one.trans hL
  refine nh_trace_absolute h0 ha (hat x hx) (hsize x hx).1 ?_
  refine nh_trace_estimate (C := C) hL hσ (hF x hx) (hF' x hx) (h₂ x hx).1 (h₂ x hx).2
    (hseg x (ball_subset_closedBall hx)) (hn x hu) (hm x hx).1 (hm x hx).2 (he x hu) hf
    (hT x hu) htf hv hsV (hA x hx) hTs hT' hT₀ hδ (hs x hx) hy rfl (hg x hx).2.1
    ((hg x hx).2.2.trans (hsize x hx).2)
    ((mul_le_mul_of_nonneg_left (hsize x hx).1 (by positivity)).trans hsmall)
    (ho' x hx) hc.1 hc.2 ?_ ?_
  · intro k
    have hd := hdx (Q (E k x))
    dsimp only at hd
    rw [hq' x hx] at hd
    exact hd
  intro i j
  have h₀ := hlx i j
  dsimp only at h₀
  rw [← hTm,hY x hx] at h₀
  exact h₀

end RemovableSingularityLean.OneSidedCurvature
