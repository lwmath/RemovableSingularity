/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.SlotNorm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum

/-!
# Comparing tensor norms in H2

§1. In an arbitrary orthonormal frame of a
three-dimensional real inner product space, the Hilbert norm of each
tensor of order ≤ 3 lies between its multilinear operator norm and
√27 times that norm. The common constant can therefore be chosen
before the point, unit normal and frame.
-/

public section

open Bundle
open scoped Bundle ContDiff Manifold RealInnerProductSpace

namespace RemovableSingularityLean

noncomputable section

section Tensors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (b : OrthonormalBasis (Fin 3) ℝ E)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ)

/-- The Hilbert norm computed in the given orthonormal frame. -/
@[expose] def frameTensorNorm : ℝ :=
  Real.sqrt (∑ r : Fin k → Fin 3, (L (fun i => b (r i))) ^ 2)

theorem opNorm_le_frameTensorNorm : ‖L‖ ≤ frameTensorNorm b L := by
  refine ContinuousMultilinearMap.opNorm_le_bound (Real.sqrt_nonneg _) ?_
  intro m
  let c : (Fin k → Fin 3) → ℝ := fun r => ∏ i, b.repr (m i) (r i)
  let a : (Fin k → Fin 3) → ℝ := fun r => L (fun i => b (r i))
  have hs : L m = ∑ r, a r * c r := by
    have hu := L.map_sum (α := fun _ => Fin 3) (fun i j => b.repr (m i) j • b j)
    simp_rw [b.sum_repr] at hu
    rw [hu]
    apply Finset.sum_congr rfl
    intro r _
    rw [L.map_smul_univ, smul_eq_mul, mul_comm]
  have hc : ∑ r, c r ^ 2 = (∏ i, ‖m i‖) ^ 2 := by
    have h := Fintype.prod_sum (κ := fun _ : Fin k => Fin 3)
      (fun i j => (b.repr (m i) j) ^ 2)
    simp_rw [← EuclideanSpace.real_norm_sq_eq, LinearIsometryEquiv.norm_map, Finset.prod_pow] at h
    exact h.symm
  have h := Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a c)
  rw [← hs, Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    hc,Real.sqrt_sq (Finset.prod_nonneg fun _ _ => norm_nonneg _)] at h
  exact h

theorem frameTensorNorm_le_opNorm (hk : k ≤ 3) :
    frameTensorNorm b L ≤ Real.sqrt 27 * ‖L‖ := by
  have he (r : Fin k → Fin 3) : (L (fun i => b (r i))) ^ 2 ≤ ‖L‖ ^ 2 := by
    have h := L.le_opNorm (fun i => b (r i))
    rw [← sq_abs]
    simp only [Real.norm_eq_abs, b.norm_eq_one,Finset.prod_const_one,mul_one] at h
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun r _ => he r)
  have hc : Fintype.card (Fin k → Fin 3) ≤ 27 := by
    rw [Fintype.card_fun, Fintype.card_fin,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide : 0 < 3) hk
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  have h := Real.sqrt_le_sqrt (hsum.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc :
      (Fintype.card (Fin k → Fin 3) : ℝ) ≤ 27) (sq_nonneg _)))
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 27),Real.sqrt_sq (norm_nonneg _)] at h
  exact h

end Tensors

local notation "I₃" => 𝓘(ℝ, E3)
local notation "T" => TangentSpace I₃

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
    [RiemannianBundle (fun x : N => T x)]
    [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => T x)]
    {G : (x : N) → T x → ℝ} {x : N} {ν : T x}

local notation "F₁" => ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T x) ℝ
local notation "F₂" => ContinuousMultilinearMap ℝ (fun _ : Fin 2 => T x) ℝ
local notation "F₃" => ContinuousMultilinearMap ℝ (fun _ : Fin 3 => T x) ℝ

/-- The same nine forms work for all frames and bounds, so that no
choice of frame can change the comparison constants. -/
theorem mixed_frame_comparison
    (hG : ∀ (y : N) (v : T y), v ≠ 0 → ContMDiffAt (I₃).tangent 𝓘(ℝ, ℝ) 3
      (fun q : TangentBundle I₃ N => G q.1 q.2) ⟨y, v⟩)
    (hν : ‖ν‖ = 1) :
    let f : SlotFunction N := fun y v _ => G y v
    ∃ (L0 L1 : F₁) (L2 L3 L4 : F₂) (L5 L6 L7 L8 : F₃),
      (∀ w : Fin 3 → T x, (horizontal 0 f) x ν w =
        L0 (fun j => w (Fin.ofNat 3 j.val))) ∧
      (∀ w : Fin 3 → T x, (vertical 0 f) x ν w =
        L1 (fun j => w (Fin.ofNat 3 j.val))) ∧
      (∀ w : Fin 3 → T x, (horizontal 0 (horizontal 1 f)) x ν w =
        L2 (fun j => w (Fin.ofNat 3 j.val))) ∧
      (∀ w : Fin 3 → T x, (horizontal 0 (vertical 1 f)) x ν w =
        L3 (fun j => w (Fin.ofNat 3 j.val))) ∧
      (∀ w : Fin 3 → T x, (vertical 0 (vertical 1 f)) x ν w =
        L4 (fun j => w (Fin.ofNat 3 j.val))) ∧
      (∀ w : Fin 3 → T x, (horizontal 0 (horizontal 1 (horizontal 2 f))) x ν w =
        L5 (fun j => w (Fin.ofNat 3 j.val))) ∧
      (∀ w : Fin 3 → T x, (horizontal 0 (horizontal 1 (vertical 2 f))) x ν w =
        L6 (fun j => w (Fin.ofNat 3 j.val))) ∧
      (∀ w : Fin 3 → T x, (horizontal 0 (vertical 1 (vertical 2 f))) x ν w =
        L7 (fun j => w (Fin.ofNat 3 j.val))) ∧
      (∀ w : Fin 3 → T x, (vertical 0 (vertical 1 (vertical 2 f))) x ν w =
        L8 (fun j => w (Fin.ofNat 3 j.val))) ∧
      ∀ b : OrthonormalBasis (Fin 3) ℝ (T x), ∀ B : ℝ,
        let S := frameTensorNorm b L0 + frameTensorNorm b L1 + frameTensorNorm b L2 +
          frameTensorNorm b L3 + frameTensorNorm b L4 + frameTensorNorm b L5 +
          frameTensorNorm b L6 + frameTensorNorm b L7 + frameTensorNorm b L8
        (S ≤ B → mixed_derivatives_bounded G x ν B) ∧
        (mixed_derivatives_bounded G x ν B → S ≤ Real.sqrt 27 * B) := by
  intro f
  obtain ⟨L0,L1,L2,L3,L4,L5,L6,L7,L8,h0,h1,h2,h3,h4,h5,h6,h7,h8,hs⟩ :=
    mixed_derivative_norms hG hν
  refine ⟨L0,L1,L2,L3,L4,L5,L6,L7,L8,h0,h1,h2,h3,h4,h5,h6,h7,h8,?_⟩
  intro b B S
  rw [hs B]
  constructor
  · intro h
    refine le_trans ?_ h
    unfold S
    repeat' first | apply add_le_add | exact opNorm_le_frameTensorNorm b _
  · intro h
    have hu := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 27)
    simp only [mul_add] at hu
    refine le_trans ?_ hu
    unfold S
    repeat' first | apply add_le_add | exact frameTensorNorm_le_opNorm b _ (by decide)

/-- Absorb any uniform factor C ≥ 1 in H2 by replacing the common
witness with l/C in all three hypotheses. -/
theorem elliptic_integrand_of_scaled_h2 {l C : ℝ} (hl : 0 < l) (hl' : l ≤ 1) (hC : 1 ≤ C)
    (hhom : ∀ (x : N) (v : T x) (t : ℝ), G x (t • v) = |t| * G x v)
    (hG : ∀ (y : N) (v : T y), v ≠ 0 → ContMDiffAt (I₃).tangent 𝓘(ℝ, ℝ) 3
      (fun q : TangentBundle I₃ N => G q.1 q.2) ⟨y, v⟩)
    (h : ∀ (x : N) (n : T x), ‖n‖ = 1 →
      (l ≤ G x n ∧ G x n ≤ l⁻¹) ∧ mixed_derivatives_bounded G x n (C * l⁻¹) ∧
      ∀ v : T x, ⟪n,v⟫ = 0 → l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G x)) n v v) :
    elliptic_integrand G := by
  have hc : 0 < C := lt_of_lt_of_le one_pos hC
  have hp := div_pos hl hc
  have hle : l / C ≤ l := div_le_self hl.le hC
  refine ⟨hhom,hG,l / C,hp,hle.trans hl',?_⟩
  intro x n hn
  obtain ⟨⟨hlower,hupper⟩,hm,hell⟩ := h x n hn
  refine ⟨⟨hle.trans hlower, hupper.trans (inv_anti₀ hp hle)⟩,?_,?_⟩
  · rwa [inv_div, div_eq_mul_inv]
  · intro v hv
    exact (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans (hell v hv)

end

end RemovableSingularityLean
