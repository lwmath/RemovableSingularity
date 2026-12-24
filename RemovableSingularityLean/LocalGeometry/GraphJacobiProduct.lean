/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphVariation
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Finite compositions of local Jacobi maps

§2. Each short flow starts at the preceding endpoint. At that
state restart the parallel frame and apply the next differential
in the original position and velocity coordinates.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Phase" => E × E
local notation "Frame" => E →L[ℝ] E
local notation "Op" => (E × E) →L[ℝ] (E × E)

variable {u : E → ℝ} {Ψ : ℝ → (E × E) → E × E} {W : Set (E × E)} {R : ℝ}
  {P : (E × E) → ℝ → E →L[ℝ] E} {Z : (E × E) → ℝ → (E × E) →L[ℝ] (E × E)}
local notation "O" => Ioo (-R) R

/-- Ordered composition of the short-time Jacobi maps for n equal time steps. -/
@[expose] noncomputable def graphJacobiProduct (u : E → ℝ) (Ψ : ℝ → Phase → Phase)
    (P : Phase → ℝ → Frame) (Z : Phase → ℝ → Op) (s : ℝ) (x : Phase) : ℕ → Op
  | 0 => ContinuousLinearMap.id ℝ _
  | k + 1 =>
      let y := (Ψ s)^[k] x
      (graphVariation u (fun r => Ψ r y) (P y) (Z y) s).comp
        (graphJacobiProduct u Ψ P Z s x k)

theorem hasFDerivAt_graphJacobiProduct
    (hjac : ∀ x ∈ W, ∀ s ∈ O, HasFDerivAt (Ψ s)
      (graphVariation u (fun r => Ψ r x) (P x) (Z x) s) x)
    {s : ℝ} (hs : s ∈ O) {x : Phase} {n : ℕ} (hx : ∀ k < n, (Ψ s)^[k] x ∈ W) :
    HasFDerivAt ((Ψ s)^[n]) (graphJacobiProduct u Ψ P Z s x n) x := by
  induction n with
  | zero => exact hasFDerivAt_id x
  | succ k ih =>
    rw [Function.iterate_succ', graphJacobiProduct]
    exact (hjac _ (hx k (Nat.lt_succ_self _)) s hs).comp x
      (ih fun l hl => hx l (Nat.lt_succ_of_lt hl))

/-- The domain on which every intermediate state is a valid starting point
is open. The final state itself need not belong to the initial patch. -/
theorem isOpen_flow_steps {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Set F} {f : ℝ → F → F} (hA : IsOpen A)
    (hc : ContinuousOn (Function.uncurry f) (O ×ˢ A)) (n : ℕ) :
    IsOpen {p : ℝ × F | p.1 / n ∈ O ∧ ∀ k < n, (f (p.1 / n))^[k] p.2 ∈ A} := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨ht, hx⟩
  have hd : ContinuousAt (fun q : ℝ × F => q.1 / n) p := continuousAt_fst.div_const _
  have h (k : ℕ) (hk : k ≤ n) :
      ContinuousAt (fun q : ℝ × F => (f (q.1 / n))^[k] q.2) p := by
    induction k with
    | zero => exact continuousAt_snd
    | succ k ih =>
      have h' := ih (Nat.le_of_succ_le hk)
      simp only [Function.iterate_succ_apply']
      exact (hc.continuousAt ((isOpen_Ioo.prod hA).mem_nhds
        (show (p.1 / n, (f (p.1 / n))^[k] p.2) ∈ O ×ˢ A from ⟨ht, hx k hk⟩))).tendsto.comp
        (hd.prodMk_nhds h')
  refine (hd.eventually (isOpen_Ioo.eventually_mem ht)).and ?_
  exact (eventually_all_finite (finite_Iio n)).mpr
    (fun k hk => (h k (le_of_lt hk)).eventually (hA.eventually_mem (hx k hk)))

end RemovableSingularityLean.LocalGeometry
