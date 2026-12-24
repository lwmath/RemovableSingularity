/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Iterating a local flow in equal time steps

§2, composition along a compact segment. When a local flow
transports its vector field, the rates of change of the elapsed times
add at each composition. Only the starting point of each step must be
in the open domain of the local flow.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ψ : ℝ → F → F} {V : F → F}

/-- Apply the joint derivative to a moving time and a point moving along the field. -/
private theorem hasDerivAt_flow_step {g : ℝ → ℝ} {f : ℝ → F} {t a b : ℝ}
    (hg : HasDerivAt g a t) (hf : HasDerivAt f (b • V (f t)) t)
    (hd : DifferentiableAt ℝ (Function.uncurry Ψ) (g t, f t))
    (hz : HasDerivAt (fun s => Ψ s (f t)) (V (Ψ (g t) (f t))) (g t))
    (hcomm : fderiv ℝ (Ψ (g t)) (f t) (V (f t)) = V (Ψ (g t) (f t))) :
    HasDerivAt (fun s => Ψ (g s) (f s)) ((b + a) • V (Ψ (g t) (f t))) t := by
  let D := fderiv ℝ (Function.uncurry Ψ) (g t, f t)
  have ht : D (1, 0) = V (Ψ (g t) (f t)) :=
    (hd.hasFDerivAt.comp_hasDerivAt (l := Function.uncurry Ψ) (g t)
      ((hasDerivAt_id' (g t)).prodMk (hasDerivAt_const _ (f t)))).unique hz
  have hx : D (0, V (f t)) = V (Ψ (g t) (f t)) := by
    rw [← hcomm]
    have he : fderiv ℝ (Ψ (g t)) (f t) = D.comp (ContinuousLinearMap.inr ℝ ℝ F) :=
      (hd.hasFDerivAt.comp (f t) (hasFDerivAt_prodMk_right (g t) (f t))).fderiv
    rw [he]
    rfl
  have he : D (a, b • V (f t)) = (b + a) • V (Ψ (g t) (f t)) := by
    have hv : (a, b • V (f t)) = b • ((0 : ℝ), V (f t)) + a • ((1 : ℝ), (0 : F)) := by
      simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, mul_zero,
        Prod.mk_add_mk, zero_add, add_zero]
    rw [hv, map_add, map_smul, map_smul, hx, ht, add_smul]
  rw [← he]
  exact hd.hasFDerivAt.comp_hasDerivAt t (hg.prodMk hf)

/-- Joint C¹ regularity and the evolution equation for the composition
of `n` local flows of duration `t / n`, for either sign of `t`. -/
theorem contDiffAt_flow_iteration {W : Set F} {R : ℝ} {n : ℕ}
    (hn : 0 < n) (hW : IsOpen W)
    (hc : ContDiffOn ℝ 1 (Function.uncurry Ψ) (Ioo (-R) R ×ˢ W))
    (hz : ∀ x ∈ W, ∀ t ∈ Ioo (-R) R, HasDerivAt (fun s => Ψ s x) (V (Ψ t x)) t)
    (hcomm : ∀ x ∈ W, ∀ t ∈ Ioo (-R) R, fderiv ℝ (Ψ t) x (V x) = V (Ψ t x))
    {t : ℝ} {x : F} (ht : t / n ∈ Ioo (-R) R)
    (hx : ∀ k : ℕ, k < n → (Ψ (t / n))^[k] x ∈ W) :
    ContDiffAt ℝ 1 (fun p : ℝ × F => (Ψ (p.1 / n))^[n] p.2) (t, x) ∧
      HasDerivAt (fun s : ℝ => (Ψ (s / n))^[n] x) (V ((Ψ (t / n))^[n] x)) t := by
  have step (k : ℕ) (hk : k ≤ n) :
      ContDiffAt ℝ 1 (fun p : ℝ × F => (Ψ (p.1 / n))^[k] p.2) (t, x) ∧
      HasDerivAt (fun s : ℝ => (Ψ (s / n))^[k] x)
        ((k / (n : ℝ)) • V ((Ψ (t / n))^[k] x)) t := by
    induction k with
    | zero =>
      refine ⟨contDiffAt_snd, ?_⟩
      simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_div, zero_smul]
      exact hasDerivAt_const _ _
    | succ k ih =>
      obtain ⟨hck, hdk⟩ := ih (Nat.le_of_succ_le hk)
      have hmem := hx k (Nat.succ_le_iff.mp hk)
      have hs : ContDiffAt ℝ 1 (Function.uncurry Ψ) (t / n, (Ψ (t / n))^[k] x) :=
        hc.contDiffAt ((isOpen_Ioo.prod hW).mem_nhds ⟨ht, hmem⟩)
      simp only [Function.iterate_succ_apply', Nat.cast_succ, add_div]
      exact ⟨hs.comp₂ (contDiffAt_fst.div_const (n : ℝ)) hck,
        hasDerivAt_flow_step ((hasDerivAt_id' t).div_const (n : ℝ)) hdk
          (hs.differentiableAt one_ne_zero) (hz _ hmem _ ht) (hcomm _ hmem _ ht)⟩
  simpa only [div_self (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0), one_smul] using step n le_rfl

end RemovableSingularityLean.LocalGeometry
