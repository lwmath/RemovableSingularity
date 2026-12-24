/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.SlotLinear
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Operator norms for the nine mixed derivatives

§1. Independent direction triples attain all nine norms
at once. Fill any unused directions with the given unit normal.
-/

public section

open Bundle Set Metric NormedSpace
open scoped Bundle ContDiff Topology Manifold

namespace RemovableSingularityLean

private theorem slot_norm_max {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (hk : k ≤ 3) {n : E} (hn : ‖n‖ = 1)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ) :
    ∃ w : Fin 3 → E, (∀ i, ‖w i‖ = 1) ∧ |L (fun i => w (Fin.ofNat 3 i.val))| = ‖L‖ := by
  classical
  let S := {v : Fin k → E | ∀ i, ‖v i‖ = 1}
  have hS : IsCompact S := by
    have he : S = {v : Fin k → E | ∀ i, v i ∈ sphere (0 : E) 1} := by
      simp only [S,mem_sphere_zero_iff_norm]
    rw [he]
    exact isCompact_pi_infinite (fun _ => isCompact_sphere _ _)
  obtain ⟨m,hm,hmax⟩ := hS.exists_isMaxOn ⟨fun _ => n,fun _ => hn⟩
    L.cont.norm.continuousOn
  have heq : ‖L m‖ = ‖L‖ := by
    refine le_antisymm ?_ (ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) ?_)
    · have hunit : ∀ i, ‖m i‖ = 1 := hm
      simpa only [hunit,Finset.prod_const_one,mul_one] using L.le_opNorm m
    intro v
    let u : Fin k → E := fun i => if v i = 0 then n else normalize (v i)
    have hu : u ∈ S := by
      intro i
      by_cases h : v i = 0
      · simp [u,h,hn]
      · simp [u,h,norm_normalize h]
    have hev : (fun i => ‖v i‖ • u i) = v := by
      funext i
      by_cases h : v i = 0
      · simp [h]
      · simp [u,h,norm_smul_normalize]
    have hmap := L.map_smul_univ (fun i => ‖v i‖) u
    rw [hev] at hmap
    rw [hmap,norm_smul,Real.norm_of_nonneg (Finset.prod_nonneg (fun _ _ => norm_nonneg _)),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (hmax hu) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  let w : Fin 3 → E := fun i => if h : i.val < k then m ⟨i.val,h⟩ else n
  refine ⟨w,fun i => ?_,?_⟩
  · dsimp only [w]
    split
    · exact hm _
    · exact hn
  · have he : (fun i : Fin k => w (Fin.ofNat 3 i.val)) = m := by
      funext i
      have h : (Fin.ofNat 3 i.val).val = i.val := Nat.mod_eq_of_lt (i.isLt.trans_le hk)
      dsimp only [w]
      rw [dite_eq_left (h.trans_lt i.isLt)]
      exact congrArg m (Fin.ext h)
    rw [he,← Real.norm_eq_abs,heq]

private theorem slot_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (L : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ)
    {w : Fin 3 → E} (hw : ∀ i, ‖w i‖ = 1) :
    |L (fun i => w (Fin.ofNat 3 i.val))| ≤ ‖L‖ := by
  simpa only [Real.norm_eq_abs,hw,Finset.prod_const_one,mul_one] using
    L.le_opNorm (fun i => w (Fin.ofNat 3 i.val))

local notation "I₃" => 𝓘(ℝ, E3)
local notation "T" => TangentSpace I₃

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
    [RiemannianBundle (fun x : N => T x)]
    [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => T x)]
    {G : (x : N) → T x → ℝ} {x : N} {ν : T x}

local notation "F₁" => ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T x) ℝ
local notation "F₂" => ContinuousMultilinearMap ℝ (fun _ : Fin 2 => T x) ℝ
local notation "F₃" => ContinuousMultilinearMap ℝ (fun _ : Fin 3 => T x) ℝ

/-- The project bound with independent unit triples is exactly the sum of
the nine operator norms. The forms and the equivalence for all bounds
come from C³ off the zero section alone. -/
theorem mixed_derivative_norms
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
      ∀ B : ℝ, mixed_derivatives_bounded G x ν B ↔
        ‖L0‖ + ‖L1‖ + ‖L2‖ + ‖L3‖ + ‖L4‖ + ‖L5‖ + ‖L6‖ + ‖L7‖ + ‖L8‖ ≤ B := by
  intro f
  obtain ⟨⟨L0,h0⟩,⟨L1,h1⟩,⟨L2,h2⟩,⟨L3,h3⟩,⟨L4,h4⟩,⟨L5,h5⟩,
    ⟨L6,h6⟩,⟨L7,h7⟩,⟨L8,h8⟩⟩ :=
    mixed_slots_multilinear hG (norm_ne_zero_iff.mp (hν.trans_ne one_ne_zero))
  refine ⟨L0,L1,L2,L3,L4,L5,L6,L7,L8,h0,h1,h2,h3,h4,h5,h6,h7,h8,?_⟩
  intro B
  unfold mixed_derivatives_bounded
  dsimp only
  simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8]
  constructor
  · intro h
    obtain ⟨w0,hw0,he0⟩ := slot_norm_max (by decide) hν L0
    obtain ⟨w1,hw1,he1⟩ := slot_norm_max (by decide) hν L1
    obtain ⟨w2,hw2,he2⟩ := slot_norm_max (by decide) hν L2
    obtain ⟨w3,hw3,he3⟩ := slot_norm_max (by decide) hν L3
    obtain ⟨w4,hw4,he4⟩ := slot_norm_max (by decide) hν L4
    obtain ⟨w5,hw5,he5⟩ := slot_norm_max (by decide) hν L5
    obtain ⟨w6,hw6,he6⟩ := slot_norm_max (by decide) hν L6
    obtain ⟨w7,hw7,he7⟩ := slot_norm_max (by decide) hν L7
    obtain ⟨w8,hw8,he8⟩ := slot_norm_max (by decide) hν L8
    let w : Fin 9 → Fin 3 → T x := ![w0,w1,w2,w3,w4,w5,w6,w7,w8]
    have hw (i j) : ‖w i j‖ = 1 := by
      fin_cases i
      · exact hw0 j
      · exact hw1 j
      · exact hw2 j
      · exact hw3 j
      · exact hw4 j
      · exact hw5 j
      · exact hw6 j
      · exact hw7 j
      · exact hw8 j
    rw [← he0,← he1,← he2,← he3,← he4,← he5,← he6,← he7,← he8]
    exact h w hw
  · intro h w hw
    have hL0 := slot_norm_le L0 (hw 0)
    have hL1 := slot_norm_le L1 (hw 1)
    have hL2 := slot_norm_le L2 (hw 2)
    have hL3 := slot_norm_le L3 (hw 3)
    have hL4 := slot_norm_le L4 (hw 4)
    have hL5 := slot_norm_le L5 (hw 5)
    have hL6 := slot_norm_le L6 (hw 6)
    have hL7 := slot_norm_le L7 (hw 7)
    have hL8 := slot_norm_le L8 (hw 8)
    have h₀₁ := add_le_add hL0 hL1
    have h₀₃ := add_le_add (add_le_add h₀₁ hL2) hL3
    have h₀₅ := add_le_add (add_le_add h₀₃ hL4) hL5
    have h₀₇ := add_le_add (add_le_add h₀₅ hL6) hL7
    exact (add_le_add h₀₇ hL8).trans h

end RemovableSingularityLean
