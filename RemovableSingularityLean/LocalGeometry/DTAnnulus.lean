/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Propagating a positive lower bound

§2. Compare on a closed annulus with the inverse power of the
distance, shifted to vanish at the outer boundary. No boundary values
of the solution on its original domain are used.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff


local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

/-- The nondivergence inequality and the leading coefficient hypotheses. -/
@[expose] def dtPositive (ν K : ℝ) (A : E → Mat) (v : E → ℝ) (U : Set E) : Prop :=
  (∀ y ∈ U, 0 < v y) ∧ (∀ y ∈ U, ContDiffAt ℝ 2 v y) ∧
  (∀ y ∈ U, ∀ i j, A y i j = A y j i ∧ |A y i j| ≤ K) ∧
  (∀ y ∈ U, ∀ z : E, ν * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, A y i j * z i * z j) ∧
  (∀ y ∈ U, |∑ i, ∑ j, A y i j * D (D v) y (e i) (e j)| ≤ K * (|v y| + ‖D v y‖)) ∧
  (∀ y ∈ U, ∀ z ∈ U, ∀ i j, |A y i j - A z i j| ≤ K * dist y z)

variable {ν K r R c : ℝ} {p : E} {A : E → Mat} {v : E → ℝ} {U : Set E} {m : ℕ}

theorem dt_profile_nat (y p : E) (m : ℕ) (c b : ℝ) :
    dtProfile p m c b y = c / dist y p ^ (2*m) - b := by
  rw [dtProfile, Real.rpow_neg (sq_nonneg _), Real.rpow_natCast,
    dist_eq_norm, pow_mul, div_eq_mul_inv]

theorem dt_annulus (hν : 0 < ν) (hK : 0 < K) (hm : 1 ≤ (m : ℝ))
    (hex : 2*K < (m+1 : ℝ)*ν) (hr : 0 < r) (hR : R ≤ 1) (hc : 0 < c)
    (h : dtPositive ν K A v U) (hu : closedBall p R ⊆ U)
    (hinner : ∀ z ∈ closedBall p r, c / r ^ (2*m) ≤ v z)
    (y : E) (hy : dist y p ∈ Icc r R) :
    c / dist y p ^ (2*m) - c / R ^ (2*m) ≤ v y := by
  let b := c / R ^ (2*m)
  let f := dtProfile p m c b
  let S := closedBall p R ∩ {z | r ≤ dist z p}
  have hs : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hyS : y ∈ S := ⟨hy.2,hy.1⟩
  have hn (z) (hz : z ∈ S) : z ≠ p := dist_pos.mp (hr.trans_le hz.2)
  have hc' : ContinuousOn (fun z => f z - v z) S := fun z hz =>
    ((dt_profile_smooth _ _ _ (hn z hz)).continuousAt.sub (h.2.1 z (hu hz.1)).continuousAt).continuousWithinAt
  obtain ⟨z,hz,hmax⟩ := hs.exists_isMaxOn ⟨y,hyS⟩ hc'
  have hRp : 0 < R := hr.trans_le (hy.1.trans hy.2)
  have hb : 0 ≤ b := by unfold b; positivity
  have hzU := hu hz.1
  have hzr : r ≤ dist z p := hz.2
  have hzR : dist z p ≤ R := hz.1
  have hle : f z ≤ v z := by
    rcases hzr.eq_or_lt with he|hl
    · rw [show f z = _ from dt_profile_nat z p m c b, ← he]
      exact (sub_le_self _ hb).trans (hinner z (mem_closedBall.mpr he.ge))
    rcases hzR.eq_or_lt with he|hu'
    · rw [show f z = _ from dt_profile_nat z p m c b, he, show c / R ^ (2*m) = b from rfl, sub_self]
      exact (h.1 z hzU).le
    have hs' : S ∈ 𝓝 z := inter_mem (closedBall_mem_nhds_of_mem hu')
      (show ∀ᶠ u in 𝓝 z, r ≤ dist u p from
        ((continuousAt_id.dist continuousAt_const).eventually (lt_mem_nhds hl)).mono fun _ ht => ht.le)
    by_contra! hlt
    exact dt_no_contact hν hK hm hex hc hb (hn z hz) (by rw [← dist_eq_norm]; exact hzR.trans hR)
      (h.2.1 z hzU) (h.1 z hzU) (h.2.2.1 z hzU) (h.2.2.2.1 z hzU)
      (h.2.2.2.2.1 z hzU) hlt.le (hmax.isLocalMax hs')
  rw [← dt_profile_nat]
  exact sub_nonpos.mp ((hmax hyS).trans (sub_nonpos.mpr hle))

end RemovableSingularityLean.LocalGeometry
