/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTChain
public import RemovableSingularityLean.LocalGeometry.DTNorm
import RemovableSingularityLean.LocalGeometry.DTGradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homogeneous interior gap estimate

§2. The radius used for Harnack comparison leaves room
for the gradient estimate on disks of a common size. Scale all the
estimates by the same separation at the center.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff


local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

theorem dt_norm_mono {r p γ L L' : ℝ} {v : E → ℝ}
    (h : dtNormBound v r p γ L) (hl : L ≤ L') : dtNormBound v r p γ L' := by
  obtain ⟨hb,hh,hv,hv',hg⟩ := h
  refine ⟨fun x hx => ⟨(hb x hx).1.trans hl, (hb x hx).2.trans hl⟩,
    fun x hx y hy => (hh x hx y hy).trans (mul_le_mul_of_nonneg_right hl (by positivity)),
    hv, hv'.trans hl, ?_⟩
  intro i j
  obtain ⟨hm,hp,hn,hq⟩ := hg i j
  exact ⟨hm,hp.trans hl,hn,hq.trans hl⟩

theorem dt_interior {r R ν K p γ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hν : 0 < ν) (hK : 0 < K) (hp : 1 < p) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : E → Mat} {v : E → ℝ},
      dtPositive ν K A v (ball 0 R) →
      dtNormBound v r p γ (C * v 0) ∧ ∀ x ∈ ball (0 : E) r, v 0 ≤ C * v x := by
  obtain ⟨s,hrs,hsR⟩ := exists_between hrR
  obtain ⟨t,hst,htR⟩ := exists_between hsR
  obtain ⟨H,hH,hh⟩ := dt_harnack hν hK ((hr.trans hrs).trans hst) htR
  obtain ⟨G,hG,hg⟩ := dt_gradient hν hK
  let d := min 1 (t-s)
  have hd : 0 < d := lt_min one_pos (by linarith)
  have hH' : 0 < H := zero_lt_one.trans_le hH
  let J := G * H / d
  have hJ : 0 < J := by unfold J; positivity
  let L := max (max H J) (max K (K*(H+J)))
  have hL : 0 < L := hH'.trans_le ((le_max_left ..).trans (le_max_left ..))
  obtain ⟨C,hC,hn⟩ := dt_norm hr hrs hν hL hp hγ hγ'
  refine ⟨max C H,lt_of_lt_of_le hC (le_max_left ..),?_⟩
  intro A v h
  have h₀ := h.1 0 (mem_ball_self (hr.trans hrR))
  have hs : ball (0 : E) s ⊆ ball 0 R := ball_subset_ball hsR.le
  have ht : ball (0 : E) t ⊆ ball 0 R := ball_subset_ball htR.le
  have hheight (x) (hx : x ∈ ball (0 : E) t) : |v x| ≤ H * v 0 := by
    rw [abs_of_pos (h.1 x (ht hx))]
    exact (hh h x hx).1
  have hder (x) (hx : x ∈ ball (0 : E) s) : ‖D v x‖ ≤ J * v 0 := by
    have hu : ball x d ⊆ ball (0 : E) t := fun y hy => mem_ball.mpr (by
      linarith only [dist_triangle y x 0, mem_ball.mp hx, mem_ball.mp hy,
        show d ≤ t-s from min_le_right ..])
    have hw := hu.trans ht
    unfold J
    rw [div_mul_eq_mul_div, le_div_iff₀ hd, mul_assoc]
    exact hg A v x d _ hd (min_le_left ..) (mul_pos hH' h₀)
      (fun z hz => h.2.1 z (hw hz)) (fun z hz => hheight z (hu hz))
      (fun z hz => h.2.2.1 z (hw hz)) (fun z hz => h.2.2.2.1 z (hw hz))
      (fun z hz => h.2.2.2.2.1 z (hw hz))
      (fun z hz y hy => h.2.2.2.2.2 z (hw hz) y (hw hy))
  have hk : K ≤ L := (le_max_left ..).trans (le_max_right ..)
  have hK' : K*(H+J) ≤ L := (le_max_right ..).trans (le_max_right ..)
  have hu : H ≤ L := (le_max_left ..).trans (le_max_left ..)
  have hj : J ≤ L := (le_max_right ..).trans (le_max_left ..)
  constructor
  · have hb := hn A v (v 0) h₀ (fun z hz => h.2.1 z (hs hz))
      (fun z hz => ⟨(hheight z (ball_subset_ball hst.le hz)).trans
        (mul_le_mul_of_nonneg_right hu h₀.le), (hder z hz).trans (mul_le_mul_of_nonneg_right hj h₀.le)⟩)
      (fun z hz i j => (h.2.2.1 z (hs hz) i j).imp_right (·.trans hk))
      (fun z hz => h.2.2.2.1 z (hs hz)) (fun z hz =>
        (h.2.2.2.2.1 z (hs hz)).trans ((mul_le_mul_of_nonneg_left
          (add_le_add (hheight z (ball_subset_ball hst.le hz)) (hder z hz)) hK.le).trans
          (by rw [← add_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hK' h₀.le)))
      (fun z hz y hy i j => (h.2.2.2.2.2 z (hs hz) y (hs hy) i j).trans
        (mul_le_mul_of_nonneg_right hk dist_nonneg))
    exact dt_norm_mono hb (mul_le_mul_of_nonneg_right (le_max_left ..) h₀.le)
  · intro x hx
    exact (hh h x (ball_subset_ball (hrs.trans hst).le hx)).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (h.1 x (ball_subset_ball hrR.le hx)).le)

end RemovableSingularityLean.LocalGeometry
