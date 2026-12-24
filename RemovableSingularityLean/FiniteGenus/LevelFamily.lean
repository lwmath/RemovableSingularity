/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.LevelLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Centered stationary graphs supply the disks used for the count

§3. Fix the tolerance before choosing the
graphs or cutting the surface. The same implicit label is used for
the normal, the exceptional directions and the sliding argument.
-/

public section

open Set Metric Filter Topology NormedSpace InnerProductSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus
open RemovalCriteria

local notation "B" => ball (0 : E3) (1 / 4)
local notation "D" => Set.ofPred (fun d : E3 => 1 / 2 < ‖d‖)
local notation "I" => Icc (-(1 / 2 : ℝ)) (1 / 2)
local notation "J" => Ioo (-(1 / 2 : ℝ)) (1 / 2)
local notation "P" => (E3 × E3) × ℝ

theorem centered_graph_labels {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (F : E3 → E3 → ℝ) (V : P → ℝ),
      (∀ d ∈ D, V ((0,d),0) = 0) →
      (∀ p ∈ B ×ˢ D, ∀ s ∈ I, let q := (p,s)
        ContDiffAt ℝ 1 V q ∧ ‖fderiv ℝ V q‖ ≤ 2 ∧
        fderiv ℝ V q (0,1) ∈ Icc (1 / 2) (5 / 4) ∧ |V q - s| < 1 / 4 ∧
        ContDiffAt ℝ 1 (diskSpatial V) q ∧ ‖diskSpatial V q‖ < η ∧
        ‖fderiv ℝ (diskSpatial V) q‖ < η) →
      (∀ d, ‖d‖ = 1 → ∀ s ∈ J,
        (∀ y : E3, ∀ c : ℝ, V ((y + c • d,d),s) = V ((y,d),s)) ∧
        ∀ x ∈ B, ContDiffAt ℝ 2 (fun z => V ((z,d),s)) x ∧
          graphEquationAt F (diskLeaf V d s) d (leafPoint (diskLeaf V d s) d x)) →
      ∀ (M : Set E3) (R : ℝ), 0 < R → R < 1 / 4 →
      ∃ (U : E3 × E3 → ℝ) (ℓ : E3 → ℝ → E3 → ℝ),
        let W := M ∩ closedBall (0 : E3) R
        let A := sphereDiskNormal U
        let H := fun d : E3 => fun x : E3 => U (x, d)
        let K := (insert (0 : E3) W : Set E3)
        (∀ n, ‖n‖ = 1 → ∀ x ∈ W, ContDiffAt ℝ 1 U (x, n)) ∧
        (∀ n, ‖n‖ = 1 → ∀ x ∈ W, gradient (H n) x ≠ 0) ∧
        (∀ n, ‖n‖ = 1 → ∀ x ∈ ball (0 : E3) (1 / 4), ContDiffAt ℝ 1 A (x, n)) ∧
        (∀ n, ‖n‖ = 1 → ∀ x ∈ ball (0 : E3) (1 / 4), directionError (A ∘ Prod.mk x) n < 1) ∧
        (∀ d, ‖d‖ = 1 → ∀ x ∈ W, U (x, d) = 0 →
          ∃ w, ⟪d, w⟫ = 0 ∧ ‖w‖ ≤ 1 ∧ ‖x‖ / 2 ≤ ‖fderiv ℝ (fun n => U (x, n)) d w‖) ∧
        (∀ d, ‖d‖ = 1 → ∀ x ∈ W, ∀ᶠ y in 𝓝 x,
          U (y, d) ∈ I ∧ ℓ d (U (y, d)) y = 0 ∧ AntitoneOn (fun s => ℓ d s y) I) ∧
        (∀ d, ‖d‖ = 1 → ∀ x ∈ W,
          ContDiffAt ℝ 1 (fun z : E3 × ℝ => ℓ d z.2 z.1) (x, U (x, d))) ∧
        (∀ d, ‖d‖ = 1 → ∀ x ∈ W, fderiv ℝ (fun z : E3 × ℝ => ℓ d z.2 z.1)
          (x, U (x, d)) (0, 1) < 0) ∧
        (∀ d, ‖d‖ = 1 → ∀ x ∈ W, DifferentiableAt ℝ
          (fun z : E3 × ℝ => fderiv ℝ (ℓ d z.2) z.1) (x, U (x, d))) ∧
        (∀ d, ‖d‖ = 1 → ContinuousOn (H d) (closedBall 0 R)) ∧
        (∀ d, ‖d‖ = 1 → U (0, d) = 0) ∧
        (∀ d, ‖d‖ = 1 → ℓ d 0 0 = 0 ∧
          (∀ s ∈ J, ∀ (y : E3) (c : ℝ), ℓ d s (y + c • d) = ℓ d s y + c) ∧
          (∀ s ∈ J, ∀ x ∈ W, let y := leafPoint (ℓ d s) d x
            ContDiffAt ℝ 2 (ℓ d s) x ∧ ‖fderiv ℝ (ℓ d s) x‖ ≤ 2 ∧
            ‖fderiv ℝ (fderiv ℝ (ℓ d s)) x‖ ≤ δ ∧ ‖y‖ ≤ 3 ∧ graphEquationAt F (ℓ d s) d y) ∧
          ContinuousOn (Function.uncurry (ℓ d)) (I ×ˢ K) ∧
          (∀ x ∈ M ∩ ball (0 : E3) R, ∀ y ∈ segment ℝ (0 : E3) x,
            DifferentiableAt ℝ (ℓ d 0) y ∧ ‖fderiv ℝ (ℓ d 0) y‖ ≤ 2) ∧
          (∀ x ∈ K, ∀ s ∈ J, deriv (fun c => ℓ d c x) s ≤ -(1 / 2 : ℝ)) ∧
          (∀ x ∈ K, ℓ d (1 / 2) x < 0 ∧ 0 < ℓ d (-(1 / 2)) x)) := by
  obtain ⟨ε, hε, hlabels⟩ := disk_labels zero_lt_one
  let η := min ε (min δ (1 / 8))
  have hs : η ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have he : η ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨η, lt_min hε (lt_min hδ (by norm_num)), ?_⟩
  intro F V h0 hV hgraph M R hR hR'
  let u := graphHeight V (fun p : E3 × E3 => ⟪normalize p.2, p.1⟫) (-(1/2)) (1/2)
  have hu := hlabels η (min_le_left _ _) hs V h0 hV
  have hdD {d : E3} (hd : ‖d‖ = 1) : d ∈ D := show 1 / 2 < ‖d‖ by rw [hd]; norm_num
  have hw : closedBall (0 : E3) R ⊆ B := closedBall_subset_ball hR'
  have hk : insert 0 (M ∩ closedBall (0 : E3) R) ⊆ B :=
    insert_subset (mem_ball_self (by norm_num)) (inter_subset_right.trans hw)
  have hb (d) (hd : ‖d‖ = 1) (x) (hx : x ∈ B) :=
    leaf_label_bounds (W := V) hd hx (by
      intro s hs
      obtain ⟨hc, _, ha, h, _⟩ := hV (x,d) ⟨hx, hdD hd⟩ s hs
      exact ⟨hc, ha.1, h⟩)
  have hr (d) (hd : ‖d‖ = 1) (x) (hx : x ∈ B) (s) (ht : s ∈ I) :=
    leaf_label_regular (W := V) (x := x) (s := s) (d := d)
      (hV (x,d) ⟨hx, hdD hd⟩ s ht).1 (hV (x,d) ⟨hx, hdD hd⟩ s ht).2.2.2.2.1
      (hV (x,d) ⟨hx, hdD hd⟩ s ht).2.2.1.1
  have ht (d) (hd : ‖d‖ = 1) (x) (hx : x ∈ B) :=
    hr d hd x hx _ (Ioo_subset_Icc_self ((hu d hd).2 x hx).1)
  have hj (d) (hd : ‖d‖ = 1) (s) (ht : s ∈ J) (x) (hx : x ∈ B) :=
    leaf_graph_bounds (W := V) hd hx (Ioo_subset_Icc_self ht)
      (hV (x,d) ⟨hx, hdD hd⟩ s (Ioo_subset_Icc_self ht)).1
      (hV (x,d) ⟨hx, hdD hd⟩ s (Ioo_subset_Icc_self ht)).2.2.2.1 hs
      (hV (x,d) ⟨hx, hdD hd⟩ s (Ioo_subset_Icc_self ht)).2.2.2.2.1
      (hV (x,d) ⟨hx, hdD hd⟩ s (Ioo_subset_Icc_self ht)).2.2.2.2.2.1
      (hV (x,d) ⟨hx, hdD hd⟩ s (Ioo_subset_Icc_self ht)).2.2.2.2.2.2
      ((hgraph d hd s ht).2 x hx).1
  refine ⟨u, diskLeaf V, fun d hd x hx => ((hu d hd).2 x (hw hx.2)).2.2.1,
    fun d hd x hx => ((hu d hd).2 x (hw hx.2)).2.2.2.1,
    fun d hd x hx => ((hu d hd).2 x hx).2.2.2.2.1,
    fun d hd x hx => ((hu d hd).2 x hx).2.2.2.2.2.1,
    fun d hd x hx => ((hu d hd).2 x (hw hx.2)).2.2.2.2.2.2, ?_,
    fun d hd x hx => (ht d hd x (hw hx.2)).1,
    fun d hd x hx => (ht d hd x (hw hx.2)).2.1,
    fun d hd x hx => (ht d hd x (hw hx.2)).2.2, ?_, fun d hd => (hu d hd).1, ?_⟩
  · intro d hd x hx
    filter_upwards [isOpen_ball.mem_nhds (hw hx.2)] with y hy
    exact ⟨Ioo_subset_Icc_self ((hu d hd).2 y hy).1, ((hu d hd).2 y hy).2.1, (hb d hd y hy).1⟩
  · intro d hd x hx
    exact (((hu d hd).2 x (hw hx)).2.2.1.continuousAt.comp
      (f := fun y => (y,d)) (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt
  · intro d hd
    refine ⟨by simp [diskLeaf, h0 d (hdD hd)], ?_, ?_, ?_, ?_,
      fun x hx => (hb d hd x (hk hx)).2.1, fun x hx => (hb d hd x (hk hx)).2.2⟩
    · intro s hs y c
      simp only [diskLeaf, (hgraph d hd s hs).1 y c, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hd, one_pow, mul_one]
      exact add_sub_right_comm _ _ _
    · intro s hs x hx
      obtain ⟨hc, h₁, h₂, hy⟩ := hj d hd s hs x (hw hx.2)
      exact ⟨hc, h₁, h₂.trans he, hy, ((hgraph d hd s hs).2 x (hw hx.2)).2⟩
    · rintro ⟨s,x⟩ ⟨hs,hx⟩
      exact ((hr d hd x (hk hx) s hs).1.continuousAt.comp
        (f := Prod.swap) (continuous_swap.continuousAt (x := (s,x)))).continuousWithinAt
    · intro x hx y hy
      have hyB := (convex_ball (0 : E3) R).segment_subset (mem_ball_self hR) hx.2 hy
      have h := hj d hd 0 (by constructor <;> norm_num) y (hw (ball_subset_closedBall hyB))
      exact ⟨h.1.differentiableAt (by norm_num), h.2.1⟩

end RemovableSingularityLean.FiniteGenus
