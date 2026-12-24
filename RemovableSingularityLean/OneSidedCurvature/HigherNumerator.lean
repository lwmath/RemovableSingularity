/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherConnectionWedge
import RemovableSingularityLean.OneSidedCurvature.HigherChain
import RemovableSingularityLean.OneSidedCurvature.HigherMultiplier
import RemovableSingularityLean.LocalGeometry.JOWeakTest
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weak exterior derivative of the angular numerator

§4. Differentiate a db and b da by the weak exterior
product identity. For the connection term the coefficient 2(a²+b²)
has weak derivative 4(a da + b db). All tests are taken strictly
inside the chart.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open MeasureTheory Set Metric LocalGeometry
open scoped ENNReal RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "B" => ball (0 : Plane)
local notation "K" => closedBall (0 : Plane)
local notation "D" => fderiv ℝ
local notation "μ" => fun t : ℝ => volume.restrict (B t)

variable {r R : ℝ} {a b : Plane → ℝ} {da db : Fin 2 → Plane → ℝ}
    {E : Fin 2 → Plane → Space}

private theorem higher_numerator_weight :
    let F := fun q : ℝ × ℝ => 2 * (q.1 ^ 2 + q.2 ^ 2)
    ContDiff ℝ 1 F ∧ ∀ q z : ℝ × ℝ, D F q z = 4 * (q.1 * z.1 + q.2 * z.2) := by
  intro F
  refine ⟨contDiff_const.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)), ?_⟩
  intro q z
  have ha := hasFDerivAt_fst (𝕜 := ℝ) (p := q)
  have hb := hasFDerivAt_snd (𝕜 := ℝ) (p := q)
  have hd := ((ha.pow 2).fun_add (hb.pow 2)).const_mul 2
  rw [show D F q = _ from hd.fderiv]
  change 2 * ((2 • q.1 ^ (1 : ℕ)) * z.1 + (2 • q.2 ^ (1 : ℕ)) * z.2) = _
  rw [two_smul, two_smul, pow_one, pow_one]
  ring

private theorem higher_numerator_connection (hr : 0 < r) (hrR : r < R)
    (hE : ∀ i, ∀ x ∈ B R, ContDiffAt ℝ 1 (E i) x) :
    let ω := fun i x => ⟪D (E 0) x (e i), E 1 x⟫
    let k := fun x => ⟪D (E 0) x (e 1), D (E 1) x (e 0)⟫ -
      ⟪D (E 0) x (e 0), D (E 1) x (e 1)⟫
    (∀ i, MemLp (ω i) 4 (μ r)) ∧ IntegrableOn k (B r) ∧
    ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B r →
      (∫ x in B r, ψ x * k x) = -(∫ x in B r, D ψ x (e 0) * ω 1 x - D ψ x (e 1) * ω 0 x) := by
  intro ω k
  have he : ContinuousOn (E 1) (K r) := fun x hx =>
    (hE 1 x (closedBall_subset_ball hrR hx)).continuousAt.continuousWithinAt
  have hd (i j) : ContinuousOn (fun x => D (E i) x (e j)) (K r) := by
    intro x hx
    have hc := (hE i x (closedBall_subset_ball hrR hx)).fderiv_right (m := 0) (by decide)
    exact (hc.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have hk : ContinuousOn k (K r) :=
    ((hd 0 1).inner (hd 1 0)).sub ((hd 0 0).inner (hd 1 1))
  exact ⟨fun i => jo_disk_memLp ((hd 0 i).inner he) 4,
    (hk.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall,
    fun _ => weak_connection_wedge hr hrR hE⟩

private theorem higher_numerator_test {X Y Z : Fin 2 → Plane → ℝ} {u v ψ : Plane → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hX : ∀ i, MemLp (X i) 4 (μ r))
    (hY : ∀ i, MemLp (Y i) 4 (μ r)) (hZ : ∀ i, MemLp (Z i) 4 (μ r))
    (hu : IntegrableOn u (B r)) (hv : IntegrableOn v (B r))
    (hx : (∫ x in B r, ψ x * u x) = -(∫ x in B r, D ψ x (e 0) * X 1 x - D ψ x (e 1) * X 0 x))
    (hy : (∫ x in B r, ψ x * -u x) = -(∫ x in B r, D ψ x (e 0) * Y 1 x - D ψ x (e 1) * Y 0 x))
    (hz : (∫ x in B r, ψ x * v x) = -(∫ x in B r, D ψ x (e 0) * Z 1 x - D ψ x (e 1) * Z 0 x)) :
    (∫ x in B r, ψ x * (2 * u x + v x)) =
      -(∫ x in B r, D ψ x (e 0) * (X 1 x - Y 1 x + Z 1 x) -
        D ψ x (e 1) * (X 0 x - Y 0 x + Z 0 x)) := by
  let W := fun A : Fin 2 → Plane → ℝ => fun x => D ψ x (e 0) * A 1 x - D ψ x (e 1) * A 0 x
  have hW {A : Fin 2 → Plane → ℝ} (hA : ∀ i, MemLp (A i) 4 (μ r)) :
      IntegrableOn (W A) (B r) := by
    have hi (i j) : IntegrableOn (fun x => D ψ x (e i) * A j x) (B r) :=
      jo_disk_integrable (by norm_num) (hA j)
        ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
    exact (hi 0 1).sub (hi 1 0)
  have hp := jo_disk_memLp (r := r) hψ.continuous.continuousOn ∞
  have hi : IntegrableOn (fun x => ψ x * u x) (B r) := hu.integrable.mul_of_top_right hp
  have hj : IntegrableOn (fun x => ψ x * v x) (B r) := hv.integrable.mul_of_top_right hp
  simp only [mul_neg, integral_neg] at hy
  calc
    _ = ∫ x in B r, 2 * (ψ x * u x) + ψ x * v x := by
      refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
      ring
    _ = -(∫ x in B r, W X x - W Y x + W Z x) := by
      have hk : IntegrableOn (fun x => W X x - W Y x) (B r) := (hW hX).sub (hW hY)
      rw [integral_add (hi.const_mul 2) hj, integral_const_mul,
        integral_add hk (hW hZ), integral_sub (hW hX) (hW hY)]
      unfold W
      linarith only [hx, hy, hz]
    _ = _ := by
      congr 1
      refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
      unfold W
      ring

variable (hr : 0 < r) (hrR : r < R)
    (ha : ContinuousOn a (B R)) (hb : ContinuousOn b (B R))
    (hda : ∀ i, MemLp (da i) 4 (μ R)) (hdb : ∀ i, MemLp (db i) 4 (μ R))
    (hwa : ∀ i, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B R →
      (∫ x in B R, da i x * ψ x) = -(∫ x in B R, a x * D ψ x (e i)))
    (hwb : ∀ i, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B R →
      (∫ x in B R, db i x * ψ x) = -(∫ x in B R, b x * D ψ x (e i)))

include hr hrR ha hb hda hdb hwa hwb

private theorem higher_numerator_sum {P : Fin 2 → Plane → ℝ} {v : Plane → ℝ}
    (hP : ∀ i, MemLp (P i) 4 (μ r)) (hv : IntegrableOn v (B r))
    (hw : ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B r →
      (∫ x in B r, ψ x * v x) = -(∫ x in B r, D ψ x (e 0) * P 1 x - D ψ x (e 1) * P 0 x)) :
    let N := fun i x => a x * db i x - b x * da i x + P i x
    let dN := fun x => 2 * (da 0 x * db 1 x - da 1 x * db 0 x) + v x
    (∀ i, MemLp (N i) 4 (μ r)) ∧ IntegrableOn dN (B r) ∧
    ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B r →
      (∫ x in B r, ψ x * dN x) = -(∫ x in B r, D ψ x (e 0) * N 1 x - D ψ x (e 1) * N 0 x) := by
  intro N dN
  let X := fun i x => a x * db i x
  let Y := fun i x => b x * da i x
  let u := fun x => da 0 x * db 1 x - da 1 x * db 0 x
  have hsub : μ r ≤ μ R := Measure.restrict_mono_set _ (ball_subset_ball hrR.le)
  have hX (i) : MemLp (X i) 4 (μ r) :=
    (jo_disk_memLp (ha.mono (closedBall_subset_ball hrR)) ∞).mul ((hdb i).mono_measure hsub)
  have hY (i) : MemLp (Y i) 4 (μ r) :=
    (jo_disk_memLp (hb.mono (closedBall_subset_ball hrR)) ∞).mul ((hda i).mono_measure hsub)
  have : IsFiniteMeasure (μ r) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hi (i j) : IntegrableOn (fun x => da i x * db j x) (B r) :=
    ((hda i).mono_measure hsub |>.mono_exponent (p := 2) (by norm_num)).integrable_mul
      ((hdb j).mono_measure hsub |>.mono_exponent (p := 2) (by norm_num))
  have hu : IntegrableOn u (B r) := (hi 0 1).sub (hi 1 0)
  refine ⟨fun i => ((hX i).sub (hY i)).add (hP i), (hu.const_mul 2).add hv, ?_⟩
  intro ψ hψ hs ht
  refine higher_numerator_test hψ hX hY hP hu hv ?_ ?_ (hw ψ hψ hs ht)
  · refine (weak_wedge_product hr hrR ha hb hda hdb hwa hwb hψ hs ht).trans ?_
    congr 1
    refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
    unfold X
    ring
  · refine Eq.trans ?_ ((weak_wedge_product hr hrR hb ha hdb hda hwb hwa hψ hs ht).trans ?_)
    · refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
      ring
    · congr 1
      refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
      unfold Y
      ring

private theorem higher_numerator_chain :
    let f := fun x => 2 * (a x ^ 2 + b x ^ 2)
    let F := fun i x => 4 * (a x * da i x + b x * db i x)
    ContinuousOn f (K r) ∧ ∀ i, MemLp (F i) 4 (μ r) ∧
      ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B r →
        (∫ x in B r, F i x * ψ x) = -(∫ x in B r, f x * D ψ x (e i)) := by
  obtain ⟨hc, hd⟩ := higher_numerator_weight
  simpa only [hd] using higher_weak_pair hc hr hrR ha hb hda hdb hwa hwb

/-- The angular numerator and its weak exterior derivative on any
strictly interior disk. The frame contributes its actual connection
and the weak exterior derivative of that connection. -/
theorem higher_weak_numerator (hE : ∀ i, ∀ x ∈ B R, ContDiffAt ℝ 1 (E i) x) :
    let ω := fun i x => ⟪D (E 0) x (e i), E 1 x⟫
    let k := fun x => ⟪D (E 0) x (e 1), D (E 1) x (e 0)⟫ -
      ⟪D (E 0) x (e 0), D (E 1) x (e 1)⟫
    let Z := fun i x => a x * da i x + b x * db i x
    let N := fun i x => a x * db i x - b x * da i x + 2 * (a x ^ 2 + b x ^ 2) * ω i x
    let dN := fun x => 2 * (da 0 x * db 1 x - da 1 x * db 0 x) +
      4 * (Z 0 x * ω 1 x - Z 1 x * ω 0 x) + 2 * (a x ^ 2 + b x ^ 2) * k x
    (∀ i, MemLp (N i) 4 (μ r)) ∧ IntegrableOn dN (B r) ∧
    ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B r →
      (∫ x in B r, ψ x * dN x) = -(∫ x in B r, D ψ x (e 0) * N 1 x - D ψ x (e 1) * N 0 x) := by
  intro ω k Z N dN
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  have hs := hr.trans hrs
  let f := fun x => 2 * (a x ^ 2 + b x ^ 2)
  let F := fun i x => 4 * Z i x
  have hc := higher_numerator_chain hs hsR ha hb hda hdb hwa hwb
  obtain ⟨hω, hk, hωd⟩ := higher_numerator_connection hs hsR hE
  obtain ⟨hp, hv, hw⟩ := weak_form_multiplier (f := f) (F := F) (β := ω) (g := k) hr hrs
    (hc.1.mono ball_subset_closedBall) (fun i => (hc.2 i).1) (fun i => (hc.2 i).2) hω hk hωd
  have he : dN = fun x => 2 * (da 0 x * db 1 x - da 1 x * db 0 x) +
      (F 0 x * ω 1 x - F 1 x * ω 0 x + f x * k x) := by
    funext x
    unfold dN F f
    ring
  rw [he]
  exact higher_numerator_sum hr hrR ha hb hda hdb hwa hwb hp hv hw

end RemovableSingularityLean.OneSidedCurvature
