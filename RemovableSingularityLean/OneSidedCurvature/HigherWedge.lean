/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherMoll
import RemovableSingularityLean.LocalGeometry.GBEnergy
import RemovableSingularityLean.LocalGeometry.JOWeakTest
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Weak exterior derivative of a scalar multiple of a differential

§4. Smooth only the second coefficient. Testing the
derivatives of the first coefficient against the smooth partials
times the cutoff cancels the mixed derivatives. Strong L² convergence
of the smooth partials then gives the identity on the interior disk.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open MeasureTheory Set Filter Metric LocalGeometry
open scoped ENNReal ContDiff Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "B" => ball (0 : Plane)
local notation "K" => closedBall (0 : Plane)
local notation "D" => fderiv ℝ
local notation "μ" => fun t : ℝ => volume.restrict (B t)

variable {f g ψ : Plane → ℝ} {F G : Fin 2 → Plane → ℝ} {r R : ℝ}

private theorem higher_wedge_pairing {A : Plane → ℝ} {u : ℕ → Plane → ℝ}
    (hA : MemLp A 2 (μ r)) (hu : ∀ n, MemLp (u n) 2 (μ r))
    (ht : Tendsto (fun n => eLpNorm (fun x => u n x - g x) 2 (μ r)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in B r, A x * u n x) atTop (𝓝 (∫ x in B r, A x * g x)) := by
  refine tendsto_integral_of_L1' _ (Eventually.of_forall fun n => hA.integrable_mul (hu n)) ?_
  have h := ENNReal.Tendsto.const_mul ht (Or.inr hA.eLpNorm_ne_top)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) ?_
  intro n
  have he : (fun x => A x * u n x) - (fun x => A x * g x) =
      A • (fun x => u n x - g x) := by
    funext x
    exact (mul_sub _ _ _).symm
  dsimp only
  rw [he]
  exact eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2) one_pos

private theorem higher_wedge_smooth_right {u : Plane → ℝ}
    (hrR : r < R) (hf : ContinuousOn f (K r)) (hF : ∀ i, MemLp (F i) 2 (μ r))
    (hw : ∀ i, ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B R →
      (∫ x in B R, F i x * φ x) = -(∫ x in B R, f x * D φ x (e i)))
    (hu : ContDiff ℝ 2 u) (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ)
    (ht : tsupport ψ ⊆ B r) (i j : Fin 2) :
    (∫ x in B r, (ψ x * F i x + f x * D ψ x (e i)) * D u x (e j)) =
      -(∫ x in B r, f x * ψ x * D (D u) x (e i) (e j)) := by
  let V := fun x => D u x (e j)
  let φ := ψ * V
  have hc : ContDiff ℝ 1 V := contDiff_iff_contDiffAt.mpr fun _ =>
    (graphbound_gradient_at hu.contDiffAt (e j)).1
  have hφ : ContDiff ℝ 1 φ := hψ.mul hc
  have htφ : tsupport φ ⊆ B r := tsupport_mul_subset_left.trans ht
  have hsub : B r ⊆ B R := ball_subset_ball hrR.le
  have hw' := hw i φ hφ hs.mul_right (htφ.trans hsub)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (mt (@htφ x) hx.2), mul_zero]),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub
      (fun x hx => by rw [fderiv_of_notMem_tsupport ℝ (mt (@htφ x) hx.2), zero_apply,
        mul_zero])] at hw'
  have hi : IntegrableOn (fun x => F i x * φ x) (B r) :=
    (hF i).integrable_mul (jo_disk_memLp hφ.continuous.continuousOn 2)
  have hj : IntegrableOn (fun x => f x * D φ x (e i)) (B r) :=
    (jo_disk_memLp hf 2).integrable_mul (jo_disk_memLp
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn 2)
  have hl : IntegrableOn (fun x => f x * D ψ x (e i) * V x) (B r) :=
    (jo_disk_memLp (hf.mul
      ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn) 2).integrable_mul
      (jo_disk_memLp hc.continuous.continuousOn 2)
  calc
    _ = ∫ x in B r, F i x * φ x + f x * D ψ x (e i) * V x := by
      refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
      simp only [φ, V, Pi.mul_apply]
      ring
    _ = -(∫ x in B r, f x * D φ x (e i) - f x * D ψ x (e i) * V x) := by
      rw [integral_add hi hl, hw', integral_sub hj hl]
      ring
    _ = _ := by
      congr 1
      refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
      have he : D V x (e i) = D (D u) x (e i) (e j) :=
        (graphbound_gradient_at (hu.contDiffAt (x := x)) (e j)).2 _
      simp only [φ, fderiv_mul (hψ.differentiable one_ne_zero x)
        (hc.differentiable one_ne_zero x), add_apply, smul_apply, smul_eq_mul, he]
      ring

/-- The weak exterior derivative of the form f dg is df ∧ dg. -/
theorem weak_wedge_product (hr : 0 < r) (hrR : r < R)
    (hf : ContinuousOn f (B R)) (hg : ContinuousOn g (B R))
    (hF : ∀ i, MemLp (F i) 4 (μ R)) (hG : ∀ i, MemLp (G i) 4 (μ R))
    (hwf : ∀ i, ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B R →
      (∫ x in B R, F i x * φ x) = -(∫ x in B R, f x * D φ x (e i)))
    (hwg : ∀ i, ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B R →
      (∫ x in B R, G i x * φ x) = -(∫ x in B R, g x * D φ x (e i)))
    (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) (ht : tsupport ψ ⊆ B r) :
    (∫ x in B r, ψ x * (F 0 x * G 1 x - F 1 x * G 0 x)) =
      -(∫ x in B r, f x * (D ψ x (e 0) * G 1 x - D ψ x (e 1) * G 0 x)) := by
  obtain ⟨u, hu, _, hlim⟩ := exists_weak_smooth_approximation hr hrR hg hG hwg
  have hf' := hf.mono (closedBall_subset_ball hrR)
  have lower {a : Plane → ℝ} (ha : MemLp a 4 (μ R)) : MemLp a 2 (μ r) := by
    have : IsFiniteMeasure (μ r) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    exact (ha.mono_measure (Measure.restrict_mono_set _ (ball_subset_ball hrR.le))).mono_exponent
      (by norm_num)
  let X := fun i x => ψ x * F i x
  let Y := fun i x => f x * D ψ x (e i)
  let A := fun i x => X i x + Y i x
  have hX (i) : MemLp (X i) 2 (μ r) :=
    (jo_disk_memLp hψ.continuous.continuousOn ∞).mul (lower (hF i))
  have hY (i) : MemLp (Y i) 2 (μ r) := jo_disk_memLp (hf'.mul
    ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn) 2
  have hA (i) : MemLp (A i) 2 (μ r) := (hX i).add (hY i)
  have hp (i j) : Tendsto (fun n => ∫ x in B r, A i x * D (u n) x (e j))
      atTop (𝓝 (∫ x in B r, A i x * G j x)) := by
    refine higher_wedge_pairing (hA i) (fun n => ?_) (hlim j).2
    exact jo_disk_memLp (((hu n).continuous_fderiv (by simp)).clm_apply
      continuous_const).continuousOn 2
  have he : (∫ x in B r, A 0 x * G 1 x) = ∫ x in B r, A 1 x * G 0 x := by
    refine tendsto_nhds_unique_of_eventuallyEq (hp 0 1) (hp 1 0) (Eventually.of_forall fun n => ?_)
    have hu₂ : ContDiff ℝ 2 (u n) := (hu n).of_le (by simp)
    have h := higher_wedge_smooth_right hrR hf' (fun i => lower (hF i)) hwf hu₂ hψ hs ht
    refine (h 0 1).trans (Eq.trans ?_ (h 1 0).symm)
    congr 1
    refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
    rw [(hu₂.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num) (e 0) (e 1)]
  have hi (i j) : IntegrableOn (fun x => X i x * G j x) (B r) :=
    (hX i).integrable_mul (lower (hG j))
  have hj (i j) : IntegrableOn (fun x => Y i x * G j x) (B r) :=
    (hY i).integrable_mul (lower (hG j))
  simp only [A, add_mul] at he
  rw [integral_add (hi 0 1) (hj 0 1), integral_add (hi 1 0) (hj 1 0)] at he
  calc
    _ = ∫ x in B r, X 0 x * G 1 x - X 1 x * G 0 x := by
      simp only [X, mul_sub, mul_assoc]
    _ = -(∫ x in B r, Y 0 x * G 1 x - Y 1 x * G 0 x) := by
      rw [integral_sub (hi 0 1) (hi 1 0), integral_sub (hj 0 1) (hj 1 0)]
      linarith only [he]
    _ = _ := by simp only [Y, mul_sub, mul_assoc]

/-- The same identity for two C¹ chart coefficients, as occur in
a component of the moving frame connection. -/
theorem contDiff_wedge_product (hr : 0 < r) (hrR : r < R)
    (hf : ∀ x ∈ B R, ContDiffAt ℝ 1 f x) (hg : ∀ x ∈ B R, ContDiffAt ℝ 1 g x)
    (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) (ht : tsupport ψ ⊆ B r) :
    (∫ x in B r, ψ x * (D f x (e 0) * D g x (e 1) - D f x (e 1) * D g x (e 0))) =
      -(∫ x in B r, f x * (D ψ x (e 0) * D g x (e 1) - D ψ x (e 1) * D g x (e 0))) := by
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  have hc {u : Plane → ℝ} (hu : ∀ x ∈ B R, ContDiffAt ℝ 1 u x) :
      ContinuousOn u (B s) :=
    fun x hx => (hu x (ball_subset_ball hsR.le hx)).continuousAt.continuousWithinAt
  have hm {u : Plane → ℝ} (hu : ∀ x ∈ B R, ContDiffAt ℝ 1 u x) (i : Fin 2) :
      MemLp (fun x => D u x (e i)) 4 (μ s) := by
    refine jo_disk_memLp (fun x hx => ?_) 4
    have hd := (hu x (closedBall_subset_ball hsR hx)).fderiv_right (m := 0) (by decide)
    exact (hd.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have hw {u : Plane → ℝ} (hu : ∀ x ∈ B R, ContDiffAt ℝ 1 u x) (i : Fin 2)
      (φ : Plane → ℝ) (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) (htφ : tsupport φ ⊆ B s) :
      (∫ x in B s, D u x (e i) * φ x) = -(∫ x in B s, u x * D φ x (e i)) := by
    simpa only [smul_eq_mul, mul_comm] using jo_disk_ibp
      (fun x hx => hu x (ball_subset_ball hsR.le hx)) (e i) hφ hcφ htφ
  exact weak_wedge_product hr hrs (hc hf) (hc hg) (hm hf) (hm hg) (hw hf) (hw hg) hψ hs ht

end RemovableSingularityLean.OneSidedCurvature
