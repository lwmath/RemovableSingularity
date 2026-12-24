/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBEnergyCutoff
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import RemovableSingularityLean.LocalGeometry.GBMomentScale
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar cutoffs of arbitrarily small Dirichlet energy

For the bounded-slope estimate at §2, average concentric
cutoffs on successive doubled disks. Their gradients have disjoint
supports and each costs a bounded amount of energy in dimension two.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem cutoff_integrable {R : ℝ} {f : Plane → ℝ}
    (hc : ContDiff ℝ 1 f) (hs : tsupport f ⊆ ball (0 : Plane) R) :
    Integrable (fun y => ‖fderiv ℝ f y‖ ^ 2) := by
  have hh : HasCompactSupport f :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      (hs.trans ball_subset_closedBall)
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact (hc.continuous_fderiv one_ne_zero).norm.pow 2
  · exact (hh.fderiv ℝ).norm.comp_left (g := fun x : ℝ => x ^ 2) (by simp)

private theorem cutoff_annulus {L R : ℝ} (hR : 0 < R) {g : Plane → ℝ}
    (hc : ContDiff ℝ 1 g) (hs : tsupport g ⊆ ball (0 : Plane) (2 * R))
    (hd : ∀ y, ‖fderiv ℝ g y‖ ≤ L / R) :
    (∫ y, ‖fderiv ℝ g y‖ ^ 2) ≤ 4 * Real.pi * L ^ 2 := by
  calc
    _ = ∫ y in ball (0 : Plane) (2 * R), ‖fderiv ℝ g y‖ ^ 2 := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [fderiv_of_notMem_tsupport ℝ (fun h => hy (hs h)), norm_zero, zero_pow (by decide)]
    _ ≤ ∫ _ in ball (0 : Plane) (2 * R), (L / R) ^ 2 :=
      setIntegral_mono_on (cutoff_integrable hc hs).integrableOn
        (integrableOn_const measure_ball_ne_top) measurableSet_ball fun y _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hd y) _
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, graph_disk_area _ (by positivity)]
      field_simp
      ring

private theorem cutoff_sum_energy {R : ℝ} {f g : Plane → ℝ}
    (hf : ContDiff ℝ 1 f) (hs : tsupport f ⊆ ball (0 : Plane) R)
    (hg : ContDiff ℝ 1 g) (ht : tsupport g ⊆ ball (0 : Plane) (2 * R))
    (h1 : ∀ y ∈ ball (0 : Plane) R, g y = 1) :
    (∫ y, ‖fderiv ℝ (fun z => f z + g z) y‖ ^ 2) =
      (∫ y, ‖fderiv ℝ f y‖ ^ 2) + ∫ y, ‖fderiv ℝ g y‖ ^ 2 := by
  rw [← integral_add (cutoff_integrable hf hs) (cutoff_integrable hg ht)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [fderiv_fun_add (hf.differentiable one_ne_zero _) (hg.differentiable one_ne_zero _)]
  by_cases hy : y ∈ ball (0 : Plane) R
  · have he : g =ᶠ[𝓝 y] Function.const Plane 1 := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz using h1 z hz
    simp [he.fderiv_eq (𝕜 := ℝ)]
  · simp [fderiv_of_notMem_tsupport ℝ (show y ∉ tsupport f from fun h => hy (hs h))]

/-- A planar cutoff equal to one throughout the unit disk, with prescribed
upper bound on Dirichlet energy and finite outer radius. -/
theorem slope_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 < R ∧ ∃ η : Plane → ℝ, ContDiff ℝ 1 η ∧ tsupport η ⊆ ball (0 : Plane) R ∧
      (∀ y ∈ ball (0 : Plane) 1, η y = 1) ∧ (∀ y, |η y| ≤ 1) ∧
      (∫ y in ball (0 : Plane) R, ‖fderiv ℝ η y‖ ^ 2) ≤ ε := by
  obtain ⟨L, _, hb⟩ := graphbound_cutoff
  let C := 4 * Real.pi * L ^ 2
  have sum (n : ℕ) :
      ∃ R : ℝ, 1 < R ∧ ∃ f : Plane → ℝ, ContDiff ℝ 1 f ∧ tsupport f ⊆ ball (0 : Plane) R ∧
        (∀ y ∈ ball (0 : Plane) 1, f y = n) ∧ (∀ y, |f y| ≤ n) ∧
        (∫ y, ‖fderiv ℝ f y‖ ^ 2) ≤ n * C := by
    induction n with
    | zero => exact ⟨2, by norm_num, 0, contDiff_const, by simp, by simp, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨R, hR, f, hf, hs, h1, hm, he⟩ := ih
      have hR' : 0 < R := zero_lt_one.trans hR
      obtain ⟨g, hg, ht, hg1, hgm, _, hd⟩ := hb 0 R hR'
      refine ⟨2 * R, by linarith, fun y => f y + g y, hf.add hg, ?_, ?_, ?_, ?_⟩
      · exact (tsupport_add f g).trans (union_subset
          (hs.trans (ball_subset_ball (by linarith))) ht)
      · intro y hy
        dsimp only
        rw [h1 y hy, hg1 y (ball_subset_ball hR.le hy), Nat.cast_succ]
      · intro y
        rw [Nat.cast_succ]
        exact (abs_add_le _ _).trans (add_le_add (hm y) (hgm y))
      · rw [cutoff_sum_energy hf hs hg ht hg1, Nat.cast_succ, add_mul, one_mul]
        exact add_le_add he (cutoff_annulus hR' hg ht hd)
  obtain ⟨n, hn⟩ := exists_nat_gt (C / ε)
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by unfold C; positivity) hn
  obtain ⟨R, hR, f, hf, hs, h1, hm, he⟩ := sum n
  refine ⟨R, hR, (n : ℝ)⁻¹ • f, hf.const_smul (n : ℝ)⁻¹, ?_, ?_, ?_, ?_⟩
  · exact (tsupport_comp_subset (g := fun x : ℝ => (n : ℝ)⁻¹ • x) (smul_zero _) f).trans hs
  · intro y hy
    rw [Pi.smul_apply, smul_eq_mul, h1 y hy, inv_mul_cancel₀ hn'.ne']
  · intro y
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hn')]
    exact (mul_le_mul_of_nonneg_left (hm y) (by positivity)).trans_eq (inv_mul_cancel₀ hn'.ne')
  · simp only [fderiv_const_smul_field, Pi.smul_apply, norm_smul, norm_inv,
      Real.norm_of_nonneg hn'.le, mul_pow, integral_const_mul]
    have h := (setIntegral_le_integral (s := ball (0 : Plane) R) (cutoff_integrable hf hs)
      (ae_of_all _ fun _ => sq_nonneg _)).trans he
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    have hC := (div_lt_iff₀ hε).mp hn
    field_simp
    linarith

end RemovableSingularityLean.LocalGeometry
