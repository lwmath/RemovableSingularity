/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nested windows for the wall iteration

§4. Decrease each projected radius by ten margins.
Seven margins beyond the current radius suffice to contain the
thickened test disk. Reserving half the ambient width for a second
thickening gives every compact window the same positive margin.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem tube_wall_radii {r Δ δ : ℝ} (hr : 0 < r) (hd : 0 < Δ) (hδ : 0 < δ)
    (k : ℕ) :
    ∃ d ∈ Ioc (0 : ℝ) 1, d ≤ δ ∧ ∃ a : ℕ → ℝ, (∀ j ≤ k, r + d ≤ a j) ∧
      (∀ j, a j + 7 * d < r + Δ) ∧ ∀ j, a (j + 1) + 10 * d = a j := by
  obtain ⟨d, hd₀, hd'⟩ := exists_between
    (show 0 < min 1 (min (min r δ) (Δ / (10 * ((k : ℝ) + 1)))) by positivity)
  obtain ⟨hd₁, hsmall, hgap⟩ := (show d < 1 ∧ d < min r δ ∧ d < Δ / (10 * ((k : ℝ) + 1))
    by simpa only [lt_min_iff] using hd')
  have hwidth := (lt_div_iff₀' (by positivity : 0 < 10 * ((k : ℝ) + 1))).mp hgap
  let a := fun j : ℕ => r + d + 10 * ((k : ℝ) - j) * d
  refine ⟨d, ⟨hd₀, hd₁.le⟩, hsmall.le.trans (min_le_right _ _), a, ?_, ?_, ?_⟩
  · intro j hj
    have hkj : 0 ≤ (k : ℝ) - j := sub_nonneg.mpr (Nat.cast_le.mpr hj)
    exact le_add_of_nonneg_right (by positivity : 0 ≤ 10 * ((k : ℝ) - j) * d)
  · intro j
    unfold a
    linarith only [hd₀, hwidth, show 0 ≤ (j : ℝ) * d by positivity]
  intro j
  unfold a
  rw [Nat.cast_succ]
  ring

private theorem tube_wall_nested {U : Set E3} {P : E3 → Plane} {d : ℝ}
    {a : ℕ → ℝ} (ho : IsOpen U) (hP : Continuous P) (hd₀ : 0 < d)
    (hdec : ∀ j, a (j + 1) + 10 * d = a j) (p : Plane) :
    ∃ V : ℕ → Set E3, V 0 = U ∧ (∀ j, V (j + 1) = V j ∩ P ⁻¹' ball p (a j)) ∧
      ∀ j, IsOpen (V j) ∧ V j ⊆ U ∧
        ∀ x ∈ U, dist (P x) p < a j + 10 * d → x ∈ V j := by
  let V : ℕ → Set E3 := Nat.rec (motive := fun _ => Set E3) U
    (fun j W => W ∩ P ⁻¹' ball p (a j))
  have hstep (j : ℕ) : V (j + 1) = V j ∩ P ⁻¹' ball p (a j) := rfl
  refine ⟨V, rfl, hstep, ?_⟩
  intro j
  induction j with
  | zero => exact ⟨ho, Subset.rfl, fun _ hx _ => hx⟩
  | succ j ih =>
    rw [hstep, hdec]
    refine ⟨ih.1.inter (isOpen_ball.preimage hP), inter_subset_left.trans ih.2.1, ?_⟩
    intro x hx hpx
    exact ⟨ih.2.2 x hx (by linarith only [hd₀, hpx]), hpx⟩

private theorem tube_wall_clip {p z : Plane} {d a : ℝ} (hd₀ : 0 < d)
    (hz : z ∈ cthickening d (ball p (a + 5 * d))) : dist z p < a + 7 * d := by
  obtain ⟨y, hy, hzy⟩ := mem_thickening_iff.mp
    (cthickening_subset_thickening' (by positivity : 0 < 2 * d) (by linarith only [hd₀]) _ hz)
  have hyp : dist y p < a + 5 * d := hy
  linarith only [dist_triangle z y p, hyp, hzy]

private theorem tube_wall_last {K : Set E3} {P : E3 → Plane} {p : Plane} {r a d : ℝ}
    (hP : LipschitzWith 1 P) (hd₀ : 0 < d) (ha : r + d ≤ a) :
    ∀ x ∈ K, P x ∈ closedBall p r →
      closedBall x d ⊆ cthickening d K ∩ P ⁻¹' closedBall p (a + 7 * d) := by
  intro x hx hpx y hy
  refine ⟨closedBall_subset_cthickening hx d hy, ?_⟩
  change dist (P y) p ≤ a + 7 * d
  have hpy := hP.dist_le_mul y x
  rw [NNReal.coe_one, one_mul] at hpy
  linarith only [dist_triangle (P y) (P x) p, hpy, mem_closedBall.mp hpx, mem_closedBall.mp hy,
    ha, hd₀]

theorem tube_wall_windows {r Δ δ : ℝ} (hr : 0 < r) (hd : 0 < Δ) (hδ : 0 < δ) (k : ℕ) :
    ∃ d ∈ Ioc (0 : ℝ) 1, ∀ {U K : Set E3} {P : E3 → Plane} {p : Plane},
      IsOpen U → IsCompact K → cthickening δ K ⊆ U ∩ ball 0 (1 / 4) → LipschitzWith 1 P →
      ∃ (V L : ℕ → Set E3) (a : ℕ → ℝ) (D : ℕ → Set Plane),
      V 0 = U ∧
      (∀ j ≤ k, IsOpen (V j) ∧ V j ⊆ U ∧ IsCompact (L j) ∧
        cthickening d (L j) ⊆ V j ∩ ball 0 (1 / 4)) ∧
      (∀ j < k, let B := ball p (a j)
        r + d ≤ a j ∧ a j ≤ r + Δ ∧ V (j + 1) = V j ∩ P ⁻¹' B ∧ IsOpen (D j) ∧
        (∀ y ∈ B, closedBall y (5 * d) ⊆ D j) ∧ cthickening d (D j) ⊆ ball p (r + Δ) ∧
        (∀ x ∈ K, P x ∈ cthickening d (D j) → x ∈ L j)) ∧
      (∀ x ∈ K, P x ∈ closedBall p r → closedBall x d ⊆ L k) := by
  obtain ⟨d, hd', hsmall, a, ha, hb, hdec⟩ := tube_wall_radii hr hd (half_pos hδ) k
  have hd₀ := hd'.1
  refine ⟨d, hd', ?_⟩
  intro U K P p ho hk hδK hP
  have hK : cthickening d (cthickening d K) ⊆ U ∩ ball 0 (1 / 4) :=
    (cthickening_cthickening_subset hd₀.le hd₀.le K).trans
      ((cthickening_mono (by linarith only [hsmall] : d + d ≤ δ) K).trans hδK)
  obtain ⟨V, hv₀, hstep, hv⟩ := tube_wall_nested ho hP.continuous hd₀ hdec p
  let D := fun j => ball p (a j + 5 * d)
  let L := fun j => cthickening d K ∩ P ⁻¹' closedBall p (a j + 7 * d)
  refine ⟨V, L, a, D, hv₀, ?_, ?_, ?_⟩
  · intro j _
    have hj : IsCompact (L j) := by
      unfold L
      exact hk.cthickening.inter_right (isClosed_closedBall.preimage hP.continuous)
    refine ⟨(hv j).1, (hv j).2.1, hj, ?_⟩
    intro x hx
    have hmem := hK (cthickening_subset_of_subset d
      (show L j ⊆ cthickening d K from inter_subset_left) hx)
    refine ⟨(hv j).2.2 x hmem.1 ?_, hmem.2⟩
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp
      (cthickening_subset_thickening' (by positivity : 0 < 2 * d) (by linarith only [hd₀]) _ hx)
    have hpy : dist (P y) p ≤ a j + 7 * d := hy.2
    have hpx := hP.dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at hpx
    linarith only [dist_triangle (P x) (P y) p, hpy, hpx, hxy, hd₀]
  · intro j hj B
    refine ⟨ha j hj.le, by linarith only [hd₀, hb j], hstep j, isOpen_ball, ?_, ?_, ?_⟩
    · intro y hy z hz
      have hyp : dist y p < a j := hy
      exact mem_ball.mpr (by linarith only [dist_triangle z y p, hyp, mem_closedBall.mp hz])
    · intro z hz
      exact (tube_wall_clip (p := p) (a := a j) hd₀ hz).trans (hb j)
    · intro x hx hpx
      exact ⟨self_subset_cthickening K hx, (tube_wall_clip (p := p) (a := a j) hd₀ hpx).le⟩
  exact tube_wall_last hP hd₀ (ha k le_rfl)

end RemovableSingularityLean.OneSidedCurvature
