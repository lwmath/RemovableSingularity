/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SLEnergyLocalize
import RemovableSingularityLean.LocalGeometry.SLEnergyAlgebra
import RemovableSingularityLean.LocalGeometry.SLTap
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Small Hessian energy from a slope bound

§2. On a sufficiently large disk with small right hand side,
bounded slope forces small Hessian energy on the unit disk. The signed
Jacobian cancels and the remaining cutoff term uses planar capacity.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Metric Set
open scoped ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

/-- Interior Hessian energy with an arbitrary cutoff. -/
theorem slope_energy_bound {ν K : ℝ} (hν : 0 < ν) (hK : 0 < K) :
    ∃ M : ℝ, 0 < M ∧ ∀ {R δ : ℝ}, 1 < R → 0 < δ →
    ∀ {η : Plane → ℝ}, ContDiff ℝ 1 η → tsupport η ⊆ ball (0 : Plane) R →
      (∀ y ∈ ball (0 : Plane) 1, η y = 1) → (∀ y, |η y| ≤ 1) →
    ∀ {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {u : Plane → ℝ},
      (∀ y ∈ ball (0 : Plane) R, ContDiffAt ℝ 2 u y) →
      (∀ y ∈ ball (0 : Plane) R, ‖D u y‖ ≤ K) →
      (∀ y ∈ ball (0 : Plane) R, ∀ i j, |A y i j| ≤ K) →
      (∀ y ∈ ball (0 : Plane) R, ∀ v : Plane, ν * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, A y i j * v i * v j) →
      (∀ y ∈ ball (0 : Plane) R, |∑ i, ∑ j, A y i j * D (D u) y (e i) (e j)| ≤ δ) →
      ∀ i j, (∫ y in ball (0 : Plane) 1, |D (D u) y (e i) (e j)| ^ 2) ≤
        M * (volume.real (ball (0 : Plane) R) * δ^2 + ∫ y in ball (0 : Plane) R, ‖D η y‖^2) := by
  obtain ⟨c, C, hC, hdet⟩ := slope_entry_det hν hK
  let L := 4*K^2 + 2*K
  let M := C * (2*(1 + L^2))
  refine ⟨M, by unfold M; positivity, ?_⟩
  intro R δ hR hδ η hη hs h1 hb A u hu hd ha hell ht i j
  obtain ⟨F, hc, hsup, he, htr, hsk⟩ := slope_localize hK hR hδ hη hs h1 hb hu hd ha ht
  let H := fun y i j => D (F j) y (e i)
  let J := fun y => H y 0 0 * H y 1 1 - H y 1 0 * H y 0 1
  let Ω := ball (0 : Plane) R
  have hc' (i j) : Continuous (fun y => H y i j) :=
    ((hc j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hs' (j) : HasCompactSupport (F j) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      ((hsup j).trans ball_subset_closedBall)
  have hi {g : Plane → ℝ} (hg : Continuous g) : IntegrableOn g Ω :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hj : IntegrableOn J Ω :=
    hi (((hc' _ _).mul (hc' _ _)).sub ((hc' _ _).mul (hc' _ _)))
  have hz : (∫ y in Ω, J y) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact integral_jacobian_zero (hc 0) (hc 1) (hs' 0) (hs' 1) (e 0) (e 1)
    · intro y hy
      have hz := fderiv_of_notMem_tsupport ℝ (show y ∉ tsupport (F 0) from fun h => hy (hsup 0 h))
      simp [J, H, hz]
  have hiH : IntegrableOn (fun y => |H y i j|^2) Ω := hi ((hc' i j).abs.pow 2)
  have hiη : IntegrableOn (fun y => ‖D η y‖^2) Ω := hi ((hη.continuous_fderiv one_ne_zero).norm.pow 2)
  have hiδ : IntegrableOn (fun _ => δ^2) Ω := integrableOn_const measure_ball_ne_top
  calc
    _ = ∫ y in ball (0 : Plane) 1, |H y i j|^2 :=
      setIntegral_congr_fun measurableSet_ball fun y hy => by simp only [H, he y hy i j]
    _ ≤ ∫ y in Ω, |H y i j|^2 := setIntegral_mono_set hiH (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ (ball_subset_ball hR.le))
    _ = ∫ y in Ω, |H y i j|^2 + c*J y := by
      rw [integral_add hiH (hj.const_mul c), integral_const_mul, hz, mul_zero, add_zero]
    _ ≤ ∫ y in Ω, M*(δ^2 + ‖D η y‖^2) := by
      apply setIntegral_mono_on (hiH.add (hj.const_mul c)) ((hiδ.add hiη).const_mul M)
        measurableSet_ball
      intro y hy
      refine (hdet (F := H y) (B := δ + L*‖D η y‖) (by unfold L; positivity)
        (ha y hy) (hell y hy) (htr y hy) (hsk y hy) i j).trans ?_
      change C*(δ + L*‖D η y‖)^2 ≤ M*(δ^2 + ‖D η y‖^2)
      unfold M
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC.le
      linarith only [sq_nonneg (δ - L*‖D η y‖), sq_nonneg (L*δ), sq_nonneg ‖D η y‖]
    _ = _ := by rw [integral_const_mul, integral_add hiδ hiη, setIntegral_const, smul_eq_mul]

/-- With bounded slopes and ellipticity fixed, choose the outer radius and
forcing tolerance before choosing the solution or coefficients. -/
theorem slope_small_energy {ν K ε : ℝ} (hν : 0 < ν) (hK : 0 < K) (hε : 0 < ε) :
    ∃ R δ : ℝ, 1 < R ∧ 0 < δ ∧
    ∀ (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (u : Plane → ℝ),
      (∀ y ∈ ball (0 : Plane) R, ContDiffAt ℝ 2 u y) →
      (∀ y ∈ ball (0 : Plane) R, ‖D u y‖ ≤ K) →
      (∀ y ∈ ball (0 : Plane) R, ∀ i j, |A y i j| ≤ K) →
      (∀ y ∈ ball (0 : Plane) R, ∀ v : Plane, ν * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, A y i j * v i * v j) →
      (∀ y ∈ ball (0 : Plane) R, |∑ i, ∑ j, A y i j * D (D u) y (e i) (e j)| ≤ δ) →
      ∀ i j, (∫ y in ball (0 : Plane) 1, |D (D u) y (e i) (e j)| ^ 2) ≤ ε := by
  obtain ⟨M, hM, h⟩ := slope_energy_bound hν hK
  let a := ε / (2*M)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨R, hR, η, hc, hs, h1, hb, he⟩ := slope_cutoff ha
  let V := volume.real (ball (0 : Plane) R)
  have hV : 0 ≤ V := measureReal_nonneg
  let δ := Real.sqrt (a / (V+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : V * δ^2 ≤ a := by
    refine (mul_le_mul_of_nonneg_right (show V ≤ V+1 by linarith) (sq_nonneg δ)).trans_eq ?_
    unfold δ
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  refine ⟨R, δ, hR, hδ, ?_⟩
  intro A u hu hdu hA hell ht i j
  refine (h hR hδ hc hs h1 hb hu hdu hA hell ht i j).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add hd he) hM.le).trans_eq
    (by unfold a; field_simp; ring)

end RemovableSingularityLean.LocalGeometry
