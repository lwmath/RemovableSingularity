/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartConnectionField
public import RemovableSingularityLean.LocalGeometry.AVHorizontalDet
import RemovableSingularityLean.LocalGeometry.ChartIntegrandSmooth
import Mathlib.Tactic.Ring

/-!
# Rate of the normal in chart coordinates

§2. The pulled-back covector pairs constantly with each
constant coordinate field. Metric compatibility determines the angular
correction when differentiating this covector as a Riemannian normal.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Filter Set Topology RemovalCriteria
open scoped Bundle ContDiff Manifold RealInnerProductSpace

local notation "End₃" => E3 →L[ℝ] E3

open CovariantDerivative

local notation "I₃" => 𝓘(ℝ, E3)
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "T" => TangentSpace I₃

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => T x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => T x)]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → T x → ℝ} {y z : E3}
  (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)

include he hs

private theorem av_normal_pair (hy : y ∈ e.target)
    (V : (x : N) → T x)
    (hV : MDifferentiableAt I₃ (I₃).tangent (T% V) (e.symm y))
    (hv : ∀ q ∈ e.target, V (e.symm q) = chartNormal e q z) (u w : E3) :
    letI : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => T x) :=
      IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
    ⟪leviCivitaConnection I₃ N V (e.symm y) (chartLift e y u), chartLift e y w⟫ =
      -⟪z, chartConnection e y u w⟫ := by
  let : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => T x) :=
    IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
  let W := chartField e (fun _ => w)
  let f (x : N) := ⟪V x, W x⟫
  have hf : f =ᶠ[𝓝 (e.symm y)] (fun _ => ⟪z,w⟫) := by
    filter_upwards [e.open_source.mem_nhds (e.map_target hy)] with x hx
    obtain ⟨q,hq,rfl⟩ : ∃ q ∈ e.target, e.symm q = x := ⟨e x,e.map_source hx,e.left_inv hx⟩
    unfold f W
    rw [hv q hq, chartField_apply he hs hq, inner_chartNormal_chartLift he hs hq]
  have h₀ : mvfderiv I₃ f (e.symm y) = 0 := by
    rw [← mvfderiv_const (I := I₃) ⟪z,w⟫]
    exact hf.mfderiv_eq
  have hw := mdifferentiableAt_chartField he hs hy (differentiableAt_const w)
  have hc := isMetricCompatible_leviCivitaConnection I₃ (M := N)
  have h := hc.mvfderiv_inner_eq (chartField e (fun _ => u)) hV hw
  dsimp only at h
  unfold f W at h₀
  rw [h₀, zero_apply, chartField_apply he hs hy, chartField_apply he hs hy,
    hv y hy, leviCivita_chartField_const he hs hy, inner_chartNormal_chartLift he hs hy] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem av_normal_rate (hy : y ∈ e.target)
    (V : (x : N) → T x)
    (hV : MDifferentiableAt I₃ (I₃).tangent (T% V) (e.symm y))
    (hv : ∀ q ∈ e.target, V (e.symm q) = chartNormal e q z)
    (u : E3) (L : End₃) (A : T (e.symm y) →L[ℝ] T (e.symm y))
    (ha : ∀ v, A (chartLift e y v) = chartLift e y (L v + chartConnection e y u v)) :
    letI : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => T x) :=
      IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
    leviCivitaConnection I₃ N V (e.symm y) (chartLift e y u) +
        chartNormal e y (cofactorRate L z) =
      LinearMap.trace ℝ E3 L.toLinearMap • chartNormal e y z -
        A.adjoint (chartNormal e y z) := by
  let : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => T x) :=
    IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
  apply ext_inner_right ℝ
  intro t
  obtain ⟨w,rfl⟩ := (chartLift_bijective he hs hy).2 t
  rw [inner_add_left, av_normal_pair he hs hy V hV hv, inner_chartNormal_chartLift he hs hy,
    cofactorRate_pair, av_spatial_trace, inner_sub_left, real_inner_smul_left,
    inner_chartNormal_chartLift he hs hy, ContinuousLinearMap.adjoint_inner_left, ha,
    inner_chartNormal_chartLift he hs hy, inner_add_right]
  ring

theorem av_normal_section (hy : y ∈ e.target) (z : E3) :
    ∃ V : (x : N) → T x, MDifferentiableAt I₃ (I₃).tangent (T% V) (e.symm y) ∧
      ∀ q ∈ e.target, V (e.symm q) = chartNormal e q z := by
  let B (q : E3) := (chartMetric e q).inverse z
  have hB : DifferentiableAt ℝ B y :=
    ((contDiffAt_chartMetric_inverse he hs hy).differentiableAt (by decide)).clm_apply
      (differentiableAt_const z)
  refine ⟨chartField e B, mdifferentiableAt_chartField he hs hy hB, fun q hq => ?_⟩
  exact chartField_apply he hs hq B

end RemovableSingularityLean.LocalGeometry
