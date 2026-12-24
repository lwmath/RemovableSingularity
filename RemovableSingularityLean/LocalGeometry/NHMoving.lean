/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHMovingVolume
public import RemovableSingularityLean.LocalGeometry.NHMovingPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From fixed translations to moving translations

§2. The same constant works for every field and every
admissible displacement. Average pointwise comparisons over disks
of radius b, use the inverse Lipschitz estimate to change the center,
and transfer fixed translation bounds by Fubini.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory
open scoped ENNReal

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {F : Type*} [NormedAddCommGroup F]

theorem nh_moving_integrable {H : E → F} {f : E → E} {r R : ℝ} (n : ℕ)
    (hrR : r < R) (hR : R < 1) (hc : ContinuousOn H (ball 0 1))
    (hi : MapsTo f (ball 0 r) (ball 0 R)) (hl : LipschitzOnWith 2 f (ball 0 r)) :
    IntegrableOn (fun x => ‖H (f x) - H x‖ ^ n) (ball 0 r) := by
  have hc' := hc.mono (closedBall_subset_ball hR)
  obtain ⟨B,hB⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc'
  have hs : ball (0 : E) r ⊆ closedBall 0 R :=
    (ball_subset_ball hrR.le).trans ball_subset_closedBall
  have ht : ContinuousOn (fun x => ‖H (f x) - H x‖ ^ n) (ball 0 r) :=
    ((hc'.comp hl.continuousOn (fun _ hx => ball_subset_closedBall (hi hx))).sub
      (hc'.mono hs)).norm.pow n
  refine Integrable.mono' (integrableOn_const (C := (B+B)^n) measure_ball_ne_top)
    (ht.aestronglyMeasurable measurableSet_ball) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans
    (add_le_add (hB _ (ball_subset_closedBall (hi hx))) (hB _ (hs hx)))) n

/-- The order-n moment of the moving difference is bounded by the nth
power of the displacement scale, uniformly over both maps. -/
theorem nh_moving {n : ℕ} {r R d C : ℝ} (hrR : r < R) (hd : 0 < d)
    (hR : R + d < 1) (hC : 0 < C) :
    ∃ M : ℝ, 0 < M ∧ ∀ H : E → F, ContinuousOn H (ball 0 1) →
      (∀ z : E, ‖z‖ ≤ d → (∫ x in ball 0 R, ‖H (x+z) - H x‖ ^ n) ≤ C * ‖z‖ ^ n) →
      ∀ (g : E → E) (b : ℝ), 0 < b → 2*b ≤ d →
        (∀ x ∈ ball (0 : E) r, x + g x ∈ ball 0 R ∧ ‖g x‖ ≤ b) →
        LipschitzOnWith 2 (fun x => x + g x) (ball 0 r) →
        AntilipschitzWith 2 (fun x : ball (0 : E) r => (x : E) + g x) →
        (∫ x in ball 0 r, ‖H (x + g x) - H x‖ ^ n) ≤ M * b ^ n := by
  refine ⟨(2:ℝ)^(n-1) * 5 * 4 * C * 2^n,by positivity,?_⟩
  intro H hc hf g b hb hb' hg hl ha
  let f := fun x => x + g x
  let A := fun x => ∫ z in ball 0 (2*b), ‖H (x+z) - H x‖ ^ n
  have h₀ (x) : 0 ≤ A x := integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) _)
  have hi : MapsTo f (ball 0 r) (ball 0 R) := fun x hx => (hg x hx).1
  obtain ⟨hA,hA'⟩ := nh_moving_average hR hb' hC hc hf
  obtain ⟨hP,hP'⟩ := nh_moving_pullback hi hl ha hA h₀
  have hs : ball (0 : E) r ⊆ ball 0 R := ball_subset_ball hrR.le
  have hI := hA.mono_set hs
  have hle : (∫ x in ball 0 r, A x) ≤ ∫ x in ball 0 R, A x :=
    setIntegral_mono_set hA (ae_of_all _ h₀) (ae_of_all _ hs)
  have hU := nh_moving_integrable n hrR ((lt_add_of_pos_right R hd).trans hR) hc hi hl
  have h := setIntegral_mono_on
    (hU.mul_const (volume.real (ball (0 : E) b))) ((hI.add hP).const_mul ((2:ℝ)^(n-1)))
    measurableSet_ball (fun x hx =>
      nh_moving_point hb (by linarith) hc (hs hx) (hg x hx).1 (hg x hx).2 n)
  rw [integral_mul_const, integral_const_mul, integral_add' hI hP] at h
  have hpos : 0 < volume.real (ball (0 : E) b) := by
    rw [graph_disk_area _ hb]
    positivity
  apply le_of_mul_le_mul_right _ hpos
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add (hle.trans hA')
    (hP'.trans (mul_le_mul_of_nonneg_left hA' (by norm_num)))) (by positivity)).trans ?_)
  rw [graph_disk_area _ (by positivity : 0 < 2*b), graph_disk_area _ hb, mul_pow (2:ℝ) b n]
  exact le_of_eq (by ring)

end RemovableSingularityLean.LocalGeometry
