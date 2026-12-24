/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOWeakGradient
public import RemovableSingularityLean.LocalGeometry.JOWeakProduct

/-!
# The weak second derivative of a function of the slope

§2. This is the C² composition rule needed to apply the
graph estimate to the normal map. Only the graph's first two
classical derivatives and its weak third derivatives occur.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Metric MeasureTheory Set Topology Filter
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
local notation "B" => ball (0 : Plane)
local notation "K" => closedBall (0 : Plane)
local notation "μ" => fun t : ℝ => volume.restrict (B t)

variable {p : ℝ≥0∞} {r : ℝ}

/-- For any C² function of the slope, each pair of weak derivatives
has an explicit representative on the interior disk. -/
theorem jo_weak_slope
    {R : ℝ} (hr : r < R) (hp : 1 ≤ p) {u : Plane → ℝ}
    (hu : ∀ x ∈ B R, ContDiffAt ℝ 2 u x)
    {g : Fin 2 → Fin 2 → Fin 2 → Plane → ℝ} (hg : ∀ i j k, MemLp (g i j k) p (μ r))
    (hw : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B r →
      ∀ i j k, (∫ x in B r, g i j k x * φ x) =
        -(∫ x in B r, D (D u) x (e i) (e j) * D φ x (e k)))
    {F : Plane → V} (hF : ContDiff ℝ 2 F) :
    let N := fun x => F (gradient u x)
    let L := fun j x => D F (gradient u x) (e j)
    let T := fun i k x =>
      ∑ j, (g i j k x • L j x + D (D u) x (e i) (e j) • D (L j) x (e k))
    MemLp N p (μ r) ∧ ∀ i k, MemLp (fun x => D N x (e i)) p (μ r) ∧ MemLp (T i k) p (μ r) ∧
      ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B r →
      (∫ x in B r, φ x • D N x (e i)) = -(∫ x in B r, D φ x (e i) • N x) ∧
      (∫ x in B r, φ x • T i k x) = -(∫ x in B r, D φ x (e k) • D N x (e i)) := by
  intro N L T
  have hc (x) (hx : x ∈ K r) := hu x (closedBall_subset_ball hr hx)
  have hn (x) (hx : x ∈ K r) : ContDiffAt ℝ 1 N x :=
    (hF.contDiffAt.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).comp x
      (jo_slope_contDiffAt (hc x hx))
  refine ⟨jo_disk_memLp (fun x hx => (hn x hx).continuousAt.continuousWithinAt) p, ?_⟩
  intro i k
  let H := fun j x => D (D u) x (e i) (e j)
  let Z := fun j x => g i j k x • L j x + H j x • D (L j) x (e k)
  have hH (j) : ContinuousOn (H j) (K r) := by
    intro x hx
    have h := ((hc x hx).fderiv_right (m := 1) (by decide)).fderiv_right (m := 0) (by decide)
    exact ((h.continuousAt.clm_apply continuousAt_const).clm_apply
      continuousAt_const).continuousWithinAt
  have hL (j) (x) (hx : x ∈ K r) : ContDiffAt ℝ 1 (L j) x :=
    (((hF.contDiffAt.fderiv_right (m := 1) (by decide)).comp x
      (jo_slope_contDiffAt (hc x hx))).clm_apply contDiffAt_const)
  have hw' (j) := jo_weak_product hp (e k) (hH j) (hg i j k) (hL j)
    (fun φ hφ hs ht => (hw φ hφ hs ht i j k))
  have hz (j) : MemLp (Z j) p (μ r) := (hw' j).1
  have hd : ContinuousOn (fun x => D N x (e i)) (K r) := by
    intro x hx
    have h := (hn x hx).fderiv_right (m := 0) (by decide)
    exact (h.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  refine ⟨jo_disk_memLp hd p, ?_, ?_⟩
  · simp only [T, Fin.sum_univ_two]
    exact (hz 0).add (hz 1)
  intro φ hφ hs ht
  refine ⟨jo_disk_ibp (fun x hx => hn x (ball_subset_closedBall hx)) (e i) hφ hs ht, ?_⟩
  have hi (j) : IntegrableOn (fun x => φ x • Z j x) (B r) :=
    jo_disk_integrable hp (hz j) hφ.continuous.continuousOn
  have hdφ : Continuous (fun x => D φ x (e k)) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi' (j) : IntegrableOn (fun x => D φ x (e k) • (H j x • L j x)) (B r) :=
    jo_disk_integrable hp (jo_disk_memLp ((hH j).smul (show ContinuousOn (L j) (K r)
      from fun x hx => (hL j x hx).continuousAt.continuousWithinAt)) p) hdφ.continuousOn
  have hw'' (j) : (∫ x in B r, φ x • Z j x) =
      -(∫ x in B r, D φ x (e k) • (H j x • L j x)) := (hw' j).2 _ hφ hs ht
  calc
    _ = ∫ x in B r, φ x • Z 0 x + φ x • Z 1 x := by
      simp only [T, Fin.sum_univ_two, smul_add, Z, H]
    _ = -(∫ x in B r, D φ x (e k) • (H 0 x • L 0 x) +
        D φ x (e k) • (H 1 x • L 1 x)) := by
      rw [integral_add (hi 0) (hi 1), hw'', hw'', integral_add (hi' 0) (hi' 1), neg_add]
    _ = _ := by
      congr 1
      refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
      unfold N
      rw [jo_slope_direction (hc x (ball_subset_closedBall hx)) hF i, Fin.sum_univ_two, smul_add]

end RemovableSingularityLean.LocalGeometry
