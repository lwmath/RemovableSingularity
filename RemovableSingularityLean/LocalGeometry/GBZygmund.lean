/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBInterior
public import RemovableSingularityLean.LocalGeometry.GBCoarse
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Interior Zygmund estimate for the gradient

§2. Bounded gradient, bounded right hand side and
Lipschitz coefficients suffice. Constants precede the coefficient field
and solution. The estimate will be applied to difference quotients.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open GraphBound

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

private theorem gb_extend {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {v : E → ℝ} (hv : ∀ y ∈ ball (0 : E) R, ContDiffAt ℝ 2 v y) :
    ∃ w : E → ℝ, ContDiff ℝ 2 w ∧ ∀ y ∈ ball (0 : E) r, w =ᶠ[𝓝 y] v := by
  let b : ContDiffBump (0 : E) := ⟨r,(r+R)/2,hr,by linarith⟩
  refine ⟨fun y => b y * v y,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    by_cases hy : y ∈ ball (0 : E) R
    · exact b.contDiffAt.mul (hv y hy)
    · have h : y ∉ tsupport b := by
        rw [b.tsupport_eq]
        exact fun h => hy (closedBall_subset_ball (show b.rOut < R by dsimp [b]; linarith) h)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
      simp [hz]
  · intro y hy
    filter_upwards [b.eventuallyEq_one_of_mem_ball hy] with z hz
    simp [hz]

theorem graph_zygmund {r R ν K : ℝ} (hr : 0 < r) (hrR : r < R)
    (hν : 0 < ν) (hK : 0 < K) :
    ∃ M d : ℝ, 0 < M ∧ 0 < d ∧ ∀ (A : E → Mat) (v : E → ℝ),
      (∀ y ∈ ball (0 : E) R, ContDiffAt ℝ 2 v y) →
      (∀ y ∈ ball 0 R, ‖D v y‖ ≤ K) →
      (∀ y ∈ ball 0 R, ∀ i j, A y i j = A y j i ∧ |A y i j| ≤ K) →
      (∀ y ∈ ball 0 R, ∀ w : E,
        ν * ‖w‖ ^ 2 ≤ ∑ i, ∑ j, A y i j * w i * w j) →
      (∀ y ∈ ball 0 R, |∑ i, ∑ j, A y i j * D (D v) y (e i) (e j)| ≤ K) →
      (∀ x ∈ ball 0 R, ∀ y ∈ ball 0 R, ∀ i j, |A x i j - A y i j| ≤ K * dist x y) →
      ∀ i, ∀ x ∈ ball (0 : E) r, ∀ h : E, ‖h‖ ≤ d →
        |D v (x + h) (e i) + D v (x - h) (e i) - 2 * D v x (e i)| ≤ M * ‖h‖ := by
  let d := min ((R-r)/8) (1/3)
  have hd : 0 < d := lt_min (by linarith) (by norm_num)
  have hd' : r + 7*d < R := by linarith [show d ≤ (R-r)/8 from min_le_left ..]
  have hd1 : 3*d ≤ 1 := by linarith [show d ≤ 1/3 from min_le_right ..]
  obtain ⟨L,hL,hco⟩ := graphbound_coarse hν hK
  choose C hC hest using centered_estimate hν hK hd (show 0 ≤ 9 * L by positivity)
  refine ⟨max (C 0) (C 1),d,lt_of_lt_of_le (hC 0) (le_max_left ..),hd,?_⟩
  intro A v hv hv' ha he hf hl i x hx h hh
  let U := ball (0 : E) (r+7*d)
  have hu : U ⊆ ball (0 : E) R := ball_subset_ball hd'.le
  obtain ⟨w,hw,hw'⟩ := gb_extend (by positivity) hd' hv
  have hw1 (y) (hy : y ∈ U) : ‖D w y‖ ≤ K := by
    rw [(hw' y hy).fderiv_eq]
    exact hv' y (hu hy)
  have hw2 (y) (hy : y ∈ U) :
      |∑ j, ∑ k, A y j k * D (D w) y (e j) (e k)| ≤ K := by
    rw [(hw' y hy).fderiv.fderiv_eq]
    exact hf y (hu hy)
  have hsub (y) (hy : dist x y ≤ d) (z) (hz : dist y z ≤ 6*d) : z ∈ U := by
    rw [mem_ball, dist_comm] at hx ⊢
    linarith [dist_triangle (0 : E) x y, dist_triangle (0 : E) y z]
  have hyU (y) (hy : dist x y ≤ d) := hsub y hy y (by simpa using (by positivity : 0 ≤ 6*d))
  have hxU := hyU x (by simpa using hd.le)
  let a := fun y => ![A y 0 0, A y 0 1, A y 1 1]
  have hmat (y) (hy : y ∈ U) : coeff (a y) = A y := by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [coeff,a,(ha y (hu hy) 1 0).1]
  have hCi : C i ≤ max (C 0) (C 1) := by fin_cases i <;> simp
  rw [← (hw' _ (hyU (x+h) (by simpa using hh))).fderiv_eq,
    ← (hw' _ (hyU (x-h) (by simpa using hh))).fderiv_eq, ← (hw' _ hxU).fderiv_eq]
  refine le_trans (hest i w a x h hw ?_ ?_ ?_ ?_ ?_ hh)
    (mul_le_mul_of_nonneg_right hCi (norm_nonneg h))
  · intro y hy
    have H (j k) := (ha y (hu (hyU y hy)) j k).2
    exact (pi_norm_le_iff_of_nonneg hK.le).mpr fun j => by
      fin_cases j <;> simp [a,Real.norm_eq_abs,H]
  · intro y hy
    have H := hl x (hu hxU) y (hu (hyU y hy))
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => by
      fin_cases j <;> simp [a,Real.norm_eq_abs,H]
  · intro y hy
    rw [hmat y (hyU y hy)]
    exact he y (hu (hyU y hy))
  · intro y hy t ht ht' z hz
    have hzy : dist y (y + t • z) ≤ 6*d := by
      rw [dist_comm, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht.le]
      nlinarith
    rw [partialG, ← Real.norm_eq_abs]
    exact ((D w _).le_of_opNorm_le (hw1 _ (hsub y hy _ hzy)) _).trans_eq
      (by rw [(e).orthonormal.1, mul_one])
  · intro y hy t ht ht'
    apply int_bound (traceH_continuous hw _) ht
    have hs (z) (hz : z ∈ ball y (2*(3*t))) : z ∈ U :=
      hsub y hy z (by rw [dist_comm]; linarith [mem_ball.mp hz])
    unfold traceH
    rw [hmat y (hyU y hy)]
    exact (hco y (3*t) (by positivity) (by linarith) A w
      (fun z _ => hw.contDiffAt) (fun z hz => hw1 z (hs z hz))
      (fun z hz j k => (ha z (hu (hs z hz)) j k).2)
      (fun z hz => he z (hu (hs z hz))) (fun z hz => hw2 z (hs z hz))
      (fun z hz => hl y (hu (hyU y hy)) z (hu (hs z hz)))).2

end RemovableSingularityLean.LocalGeometry
