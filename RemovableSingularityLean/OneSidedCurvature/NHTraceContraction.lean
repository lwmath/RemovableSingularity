/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JODrift
import RemovableSingularityLean.LocalGeometry.JODriftTrace
import RemovableSingularityLean.LocalGeometry.JORadial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Jacobi contraction in the normal height comparison

§2. Resolve the target trace in the base frame, retaining
the quadratic normal correction. The first-order terms cancel by the
drift identity. Only the contraction of the height Hessian occurs.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Filter Topology ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
local notation "Joint" => (E3 × E3) →L[ℝ] (E3 × E3) →L[ℝ] ℝ

variable {F : E3 → E3 → ℝ} {x y n m : E3} {e f A : Fin 2 → E3} {T : E3 →L[ℝ] E3}

private theorem nh_target_trace (P : Bilin) (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f)
    (hte : ∀ i, ⟪n,e i⟫ = 0) (htf : ∀ i, ⟪m,f i⟫ = 0)
    (hT : T m = 0) (hP : ∀ v, P m v = 0) :
    (∑ i, P (e i) (T (e i))) + P (n-m) (T (n-m)) = ∑ i, P (f i) (T (f i)) := by
  let Q := ((compL ℝ E3 E3 ℝ).flip T).comp P
  let H : Joint := ((compL ℝ (E3 × E3) E3 ℝ).flip (snd ℝ E3 E3)).comp
    (Q.comp (fst ℝ E3 E3))
  have h := (jo_frame_trace hn he hte H).symm.trans (jo_frame_trace hm hf htf H)
  change (∑ i, P (e i) (T (e i))) + P n (T n) =
    (∑ i, P (f i) (T (f i))) + P m (T m) at h
  rw [hP,add_zero] at h
  rw [map_sub T,hT,sub_zero,map_sub,sub_apply,hP,sub_zero]
  exact h

private theorem nh_drift_cancel
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hh : ∀ᶠ z in 𝓝 x, ∀ (v : E3) (t : ℝ), F z (t • v) = |t| * F z v)
    (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (hte : ∀ i, ⟪n,e i⟫ = 0)
    (A : Fin 2 → E3) (t : ℝ) (g : E3) :
    let z := (x,n)
    let d := (t • n,-g)
    (∑ i, D (joP F) z (e i,A i) (e i) g) + joR F z e A n * t =
      -D (joH F) z d - ∑ i, D (joP F) z d (e i) (A i) := by
  intro z d
  rw [jo_drift hg hh hn he hte]
  have hd : d = t • (n,(0 : E3)) - ((0 : E3),g) := by
    ext1 <;> simp [d]
  rw [hd,joR]
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,
    Finset.sum_sub_distrib,← Finset.mul_sum]
  unfold z
  ring

/-- Exact expansion around the base jet. Here A gives the base shape
columns, T is the ambient target shape operator, and B gives the
covariant Hessian columns. No bound on the full Hessian is required. -/
theorem nh_trace_contraction
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hh : ∀ᶠ z in 𝓝 x, ∀ (v : E3) (t : ℝ), F z (t • v) = |t| * F z v)
    (hg' : ContDiffAt ℝ 3 (Function.uncurry F) (y,m))
    (hh' : ∀ (v : E3) (t : ℝ), F y (t • v) = |t| * F y v)
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f)
    (hte : ∀ i, ⟪n,e i⟫ = 0) (htf : ∀ i, ⟪m,f i⟫ = 0) (hT : T m = 0)
    (hx : joCurvature F (x,n) e A = 0)
    (hy : joCurvature F (y,m) f (fun i => T (f i)) = 0)
    (t : ℝ) (g : E3) (B : Fin 2 → E3) :
    let z := (x,n)
    let z' := (y,m)
    let d := (t • n,-g)
    let P := joP F z
    let P' := joP F z'
    let Δ := fun i => T (e i) - A i
    joJacobi F z e A t g B =
      ((∑ i, P (e i) (B i + Δ i)) + t * (∑ i, P (A i) (A i))) +
      (joH F z' - joH F z - D (joH F) z d) +
      (∑ i, (P' - P - D (joP F) z d) (e i) (A i)) +
      (∑ i, (P' - P) (e i) (Δ i)) + P' (n-m) (T (n-m)) := by
  intro z z' d P P' Δ
  have ht := nh_target_trace P' hn hm he hf hte htf hT (fun v => (joP_radial hg' hh' v).1)
  have hc := nh_drift_cancel hg hh hn he hte A t g
  change joH F z + (∑ i, P (e i) (A i)) = 0 at hx
  change joH F z' + (∑ i, P' (f i) (T (f i))) = 0 at hy
  rw [← ht] at hy
  change (∑ i, D (joP F) z (e i,A i) (e i) g) + joR F z e A n * t =
    -D (joH F) z d - ∑ i, D (joP F) z d (e i) (A i) at hc
  change ((∑ i, D (joP F) z (e i,A i) (e i) g) + ∑ i, P (e i) (B i)) +
    ((∑ i, P (A i) (A i)) + joR F z e A n) * t = _
  simp only [Δ,sub_apply,map_sub,map_add,Finset.sum_add_distrib,Finset.sum_sub_distrib] at hy ⊢
  linarith only [hx,hy,hc]

end RemovableSingularityLean.OneSidedCurvature
