/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVHorizontalNormal
public import RemovableSingularityLean.Foundations.HorizontalExtension
import RemovableSingularityLean.LocalGeometry.ChartIntegrandSmooth
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.Ring

/-!
# Simultaneous differentiation in coordinates and in the area vector

§2. First keep the coordinate normal fixed and apply the
horizontal chain rule. Add the vertical derivative of the cofactor.
The resulting radial term is evaluated by homogeneity.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Filter Set Topology RemovalCriteria
open scoped Bundle ContDiff Manifold RealInnerProductSpace

local notation "End₃" => E3 →L[ℝ] E3

local notation "D" => fderiv ℝ

private theorem av_split {F : E3 × E3 → ℝ} {y z : E3} (h : DifferentiableAt ℝ F (y,z))
    (u v : E3) : D F (y,z) (u,v) =
      D (fun q => F (q,z)) y u + D (fun w => F (y,w)) z v := by
  have hi := (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const (𝕜 := ℝ) z y)
  have hj := (hasFDerivAt_const (𝕜 := ℝ) y z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have h₁ := h.hasFDerivAt.comp y hi
  have h₂ := h.hasFDerivAt.comp z hj
  erw [h₁.fderiv, h₂.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← map_add]
  simp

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

omit he in
private theorem av_base_derivative (hG : elliptic_integrand G)
    (hy : y ∈ e.target) (hn : chartNormal e y z ≠ 0)
    (V : (x : N) → T x)
    (hV : MDifferentiableAt I₃ (I₃).tangent (T% V) (e.symm y))
    (hv : ∀ q ∈ e.target, V (e.symm q) = chartNormal e q z) (u : E3) :
    letI : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => T x) :=
      IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
    D (fun q => G (e.symm q) (chartNormal e q z)) y u =
      horizontal 0 (fun x v _ => G x v) (e.symm y) (chartNormal e y z)
        (fun _ => chartLift e y u) +
      D (G (e.symm y)) (chartNormal e y z)
        (leviCivitaConnection I₃ N V (e.symm y) (chartLift e y u)) := by
  let : IsContMDiffRiemannianBundle I₃ 1 E3 (fun x : N => T x) :=
    IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
  have hd := (hG.2.1 (e.symm y) _ hn).mdifferentiableAt (by decide)
  have h₁ := horizontal_first (G := G) hd 0 (fun _ => chartLift e y u) hV (hv y hy)
  rw [h₁, sub_add_cancel]
  rw [← hv y hy] at hd
  have h₂ : MDifferentiableAt I₃ I₁ (fun x => G x (V x)) (e.symm y) :=
    hd.comp (e.symm y) hV
  have h₃ := mvfderiv_comp_apply y h₂
    ((hs.contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)) u
  rw [mvfderiv_eq_fderiv] at h₃
  have heq : (fun q => G (e.symm q) (chartNormal e q z)) =ᶠ[𝓝 y]
      (fun x => G x (V x)) ∘ e.symm := by
    filter_upwards [e.open_target.mem_nhds hy] with q hq
    exact congrArg (G (e.symm q)) (hv q hq).symm
  rw [heq.fderiv_eq]
  exact h₃

omit he hs in
private theorem av_euler (hG : elliptic_integrand G) (x : N) {n : T x} (hn : n ≠ 0) :
    D (G x) n n = G x n := by
  have hd := (contDiffAt_integrand_fiber hG x hn).differentiableAt (by decide)
  have h := hd.hasFDerivAt.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_id' (1 : ℝ))
  rw [one_smul] at h
  apply h
  filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with r hr
  rw [hG.1, abs_of_pos hr, smul_eq_mul]

theorem av_chain (hG : elliptic_integrand G)
    (hy : y ∈ e.target) (hn : chartNormal e y z ≠ 0)
    (u : E3) (L : End₃) (A : T (e.symm y) →L[ℝ] T (e.symm y))
    (ha : ∀ v, A (chartLift e y v) = chartLift e y (L v + chartConnection e y u v)) :
    let F (p : E3 × E3) := G (e.symm p.1) (chartNormal e p.1 p.2)
    DifferentiableAt ℝ F (y,z) ∧ D F (y,z) (u,cofactorRate L z) =
      horizontal 0 (fun x v _ => G x v) (e.symm y) (chartNormal e y z)
        (fun _ => chartLift e y u) +
        (LinearMap.trace ℝ E3 L.toLinearMap * G (e.symm y) (chartNormal e y z) -
          D (G (e.symm y)) (chartNormal e y z) (A.adjoint (chartNormal e y z))) := by
  intro F
  have hm := (contMDiffAt_chartNormal he hs hy z).of_le (show 3 ≤ (4 : ℕ∞ω) by norm_cast)
  have hd : DifferentiableAt ℝ F (y,z) :=
    ((hG.2.1 (e.symm y) _ hn).comp (y,z) (f := fun p : E3 × E3 =>
      TotalSpace.mk' E3 (e.symm p.1) (chartNormal e p.1 p.2)) hm).contDiffAt.differentiableAt
        (by decide)
  obtain ⟨V,hV,hv⟩ := av_normal_section he hs hy z
  have hg := (contDiffAt_integrand_fiber hG _ hn).differentiableAt (by decide)
  have hb := hg.hasFDerivAt.comp z (chartNormal e y).hasFDerivAt
  refine ⟨hd, ?_⟩
  rw [av_split hd]
  unfold F
  erw [av_base_derivative hs hG hy hn V hV hv, hb.fderiv, ContinuousLinearMap.comp_apply,
    add_assoc, ← map_add, av_normal_rate he hs hy V hV hv u L A ha, map_sub, map_smul,
    smul_eq_mul, av_euler hG _ hn]
  rfl

end RemovableSingularityLean.LocalGeometry
