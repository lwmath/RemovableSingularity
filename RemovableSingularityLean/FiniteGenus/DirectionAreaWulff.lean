/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.FlowRegularity
public import RemovableSingularityLean.LocalGeometry.ChartCompact
public import RemovableSingularityLean.LocalGeometry.ChartHessian
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.NormNum

/-!
# Surface area on a closed window

§3. The Wulff estimate supplies finite area close to
the puncture. A compact annulus accounts for the rest of the window.
Convert the normalized surface measure to the Hausdorff measure used by
the direction charts.
-/

public section

open Set Metric Filter Topology MeasureTheory NormedSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

open RemovalCriteria LocalGeometry

local notation "B" => ball (0 : E3) 1
local notation "P₀" => B \ {(0 : E3)}
local notation "K" => closedBall (0 : E3) 1
local notation "Σ₁" => sphere (0 : E3) 1

variable {S : Set E3} {G : E3 → E3 → ℝ} {R m L : ℝ}

/-- The window radius can be chosen independently of the radius in the
Wulff monotonicity estimate. -/
theorem window_area_of_wulff
    (hs : embedded_surface S) (hsub : S ⊆ P₀) (hstat : stationary (N := E3) G S P₀)
    (hR : R < 1)
    (hm : 0 < m) (hmL : m ≤ L)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), G y (t • z) = |t| * G y z)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry G) (y, z))
    (hb : ∀ y ∈ B, ∀ z, ‖z‖ = 1 → m ≤ G y z ∧ G y z ≤ L)
    (hell : ∀ y ∈ B, ∀ z, ‖z‖ = 1 → ∀ v : E3, ⟪z, v⟫ = 0 →
      m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G y)) z v v)
    (hd : ∀ y ∈ B, ∀ z, ‖z‖ = 1 →
      ‖fderiv ℝ (fun p => G p z) y‖ ≤ L ∧ ‖fderiv ℝ (G y) z‖ ≤ L ∧
      ‖fderiv ℝ (fun p => gradient (G p) z) y‖ ≤ L ∧
      ‖fderiv ℝ (fun p => fderiv ℝ (gradient (G p)) z) y‖ ≤ L) :
    μH[2] (S ∩ closedBall (0 : E3) R) < ∞ := by
  obtain ⟨_, _, _, _, _, _, hpow⟩ := wulff_power_and_stationarity_of_surface hm hmL
  obtain ⟨_, _, _, _, _, _, _, _, hfin, _⟩ := hpow hh hg hb hell hd hsub hs hstat
  obtain ⟨r, hr, harea, _⟩ := (eventually_mem_nhdsWithin.and hfin).exists
  have ha : closedBall (0 : E3) R \ ball 0 r ⊆ P₀ := by
    rintro x ⟨hx, hx'⟩
    refine ⟨closedBall_subset_ball hR hx, fun hz => hx' ?_⟩
    rw [mem_singleton_iff.mp hz]
    exact mem_ball_self hr
  have hk : IsCompact (closedBall (0 : E3) R \ ball 0 r) :=
    (isCompact_closedBall _ _).diff isOpen_ball
  have hann := punctured_area_lt_top_of_stationary hm (fun x hx n hn => (hb x hx n hn).1)
    hstat _ hk ha
  rw [Measure.restrict_apply (isOpen_ball.sdiff isClosed_singleton).measurableSet] at harea
  rw [Measure.restrict_apply hk.measurableSet] at hann
  have hboth : surfaceMeasure E3 (S ∩ closedBall (0 : E3) R) < ∞ := by
    refine lt_of_le_of_lt (measure_mono ?_) ((measure_union_le _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨harea, hann⟩))
    rintro x ⟨hx, hx'⟩
    by_cases h : x ∈ ball (0 : E3) r
    · exact Or.inl ⟨⟨h, (hsub hx).2⟩, hx⟩
    · exact Or.inr ⟨⟨hx', h⟩, hx⟩
  rw [surfaceMeasure, smul_apply, smul_eq_mul] at hboth
  rcases ENNReal.mul_lt_top_iff.mp hboth with h | h | h
  · exact h.2
  · exact ((ENNReal.ofReal_pos.mpr (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4))).ne' h).elim
  · exact h.trans_lt ENNReal.zero_lt_top

section Partial

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : E3 × E3 → V} {q : E3 × E3} {j : ℕ}

private theorem position_derivative (hf : ContDiffAt ℝ (j + 1) F q) :
    ContDiffAt ℝ j (fun p : E3 × E3 => fderiv ℝ (fun x => F (x, p.2)) p.1) q := by
  have hc : ContDiffAt ℝ (j + 1)
      (Function.uncurry (fun p : E3 × E3 => fun x => F (x, p.2))) (q, q.1) :=
    hf.comp (f := fun z : (E3 × E3) × E3 => (z.2, z.1.2)) (q, q.1)
      (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  exact hc.fderiv contDiffAt_fst le_rfl

private theorem normal_derivative (hf : ContDiffAt ℝ (j + 1) F q) :
    ContDiffAt ℝ j (fun p : E3 × E3 => fderiv ℝ (fun n => F (p.1, n)) p.2) q := by
  have hc : ContDiffAt ℝ (j + 1)
      (Function.uncurry (fun p : E3 × E3 => fun n => F (p.1, n))) (q, q.2) :=
    hf.comp (f := fun z : (E3 × E3) × E3 => (z.1.1, z.2)) (q, q.2)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact hc.fderiv contDiffAt_snd le_rfl

end Partial

private theorem uniform_wulff_derivatives
    (hg : ∀ x ∈ K, ∀ n : E3, ‖n‖ = 1 → ContDiffAt ℝ 3 (Function.uncurry G) (x, n)) :
    ∃ C : ℝ, ∀ x ∈ K, ∀ n : E3, ‖n‖ = 1 →
      ‖fderiv ℝ (fun y => G y n) x‖ ≤ C ∧ ‖fderiv ℝ (G x) n‖ ≤ C ∧
      ‖fderiv ℝ (fun y => gradient (G y) n) x‖ ≤ C ∧
      ‖fderiv ℝ (fun y => fderiv ℝ (gradient (G y)) n) x‖ ≤ C := by
  let A := fun p : E3 × E3 =>
    (fderiv ℝ (fun x => G x p.2) p.1, fderiv ℝ (G p.1) p.2,
      fderiv ℝ (fun x => gradient (G x) p.2) p.1,
      fderiv ℝ (fun x => fderiv ℝ (gradient (G x)) p.2) p.1)
  have hc : ContinuousOn A (K ×ˢ Σ₁) := by
    rintro ⟨x, n⟩ ⟨hx, hn⟩
    have h := hg x hx n (mem_sphere_zero_iff_norm.mp hn)
    have h₁ := position_derivative (j := 2) h
    have h₂ := normal_derivative (j := 2) h
    have hgrad : ContDiffAt ℝ 2 (fun p : E3 × E3 => gradient (G p.1) p.2) (x, n) :=
      (InnerProductSpace.toDual ℝ E3).symm.contDiff.contDiffAt.comp _ h₂
    have h₃ := position_derivative (j := 1) hgrad
    have h₄ := position_derivative (j := 0) (normal_derivative (j := 1) hgrad)
    exact (h₁.continuousAt.prodMk (h₂.continuousAt.prodMk
      (h₃.continuousAt.prodMk h₄.continuousAt))).continuousWithinAt
  have hk : IsCompact (K ×ˢ Σ₁) := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (f := A) hc
  refine ⟨C, fun x hx n hn => ?_⟩
  simpa only [A, Prod.norm_def, max_le_iff] using hC (x, n) ⟨hx, mem_sphere_zero_iff_norm.mpr hn⟩

private theorem upper_from_joint {D : E3 × E3 →L[ℝ] E3 × E3 →L[ℝ] ℝ}
    (h : ‖D‖ ≤ L) (v : E3) : D (0, v) (0, v) ≤ L * ‖v‖ ^ 2 := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine ((D (0, v)).le_opNorm _).trans ?_
  have hnorm : ‖((0, v) : E3 × E3)‖ = ‖v‖ := by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  rw [sq, ← mul_assoc, ← hnorm]
  exact mul_le_mul_of_nonneg_right (D.le_of_opNorm_le h _) (norm_nonneg _)

/-- The compact estimates for the chart integrand furnish a common pair
of constants for the Wulff test and the angular Jacobian comparison. -/
theorem compact_wulff_bounds
    (hg : ∀ x ∈ K, ∀ n : E3, ‖n‖ = 1 → ContDiffAt ℝ 3 (Function.uncurry G) (x, n))
    (hpos : ∀ x ∈ K, ∀ n : E3, ‖n‖ = 1 → 0 < G x n)
    (hell : ∀ x ∈ K, ∀ n : E3, ‖n‖ = 1 → ∀ v, ⟪n, v⟫ = 0 → v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (G x)) n v v) :
    ∃ m L : ℝ, 0 < m ∧ m ≤ L ∧ ∀ x ∈ K, ∀ n : E3, ‖n‖ = 1 →
      (m ≤ G x n ∧ G x n ≤ L) ∧
      (∀ v, ⟪n, v⟫ = 0 → m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G x)) n v v ∧
        fderiv ℝ (fderiv ℝ (G x)) n v v ≤ L * ‖v‖ ^ 2) ∧
      ‖fderiv ℝ (fun y => G y n) x‖ ≤ L ∧ ‖fderiv ℝ (G x) n‖ ≤ L ∧
      ‖fderiv ℝ (fun y => gradient (G y) n) x‖ ≤ L ∧
      ‖fderiv ℝ (fun y => fderiv ℝ (gradient (G y)) n) x‖ ≤ L := by
  have he (x) (hx : x ∈ K) (n) (hn : ‖n‖ = 1) (v) :
      fderiv ℝ (fderiv ℝ (G x)) n v v =
        fderiv ℝ (fderiv ℝ (Function.uncurry G)) (x, n) (0, v) (0, v) :=
    chart_vertical_hessian ((hg x hx n hn).of_le (by norm_num)) v v
  obtain ⟨m, M, hm, _, hM⟩ := chart_compact_bounds
    (F := Function.uncurry G) (isCompact_closedBall _ _) hg hpos (by
      intro x hx n hn v hv hv'
      rw [← he x hx n hn v]
      exact hell x hx n hn v hv hv')
  obtain ⟨C, hC⟩ := uniform_wulff_derivatives hg
  let L := max m (max M C)
  have hML : M ≤ L := le_max_of_le_right (le_max_left _ _)
  have hCL : C ≤ L := le_max_of_le_right (le_max_right _ _)
  refine ⟨m, L, hm, le_max_left _ _, fun x hx n hn => ?_⟩
  obtain ⟨hb, hd, ht⟩ := hM x hx n hn
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hC x hx n hn
  refine ⟨⟨hb.1, hb.2.trans hML⟩, fun v hv => ?_, h₁.trans hCL, h₂.trans hCL,
    h₃.trans hCL, h₄.trans hCL⟩
  rw [he x hx n hn v]
  exact ⟨ht _ hv, upper_from_joint (hd.2.1.trans hML) v⟩

end RemovableSingularityLean.FiniteGenus
