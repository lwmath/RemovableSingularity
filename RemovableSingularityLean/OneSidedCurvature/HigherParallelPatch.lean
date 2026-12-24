/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherDerivativeWindow
public import RemovableSingularityLean.OneSidedCurvature.HigherDerivative
public import RemovableSingularityLean.OneSidedCurvature.HigherLocal
import Mathlib.Tactic.Positivity

/-!
# A single coefficient bound on actual tangent graphs

§4. Start with an unscaled normal chart. Continue the
strict inequality from its parallel center while keeping both frame
terms in the covariant derivative.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Filter Topology LocalGeometry FiniteGenus RemovalCriteria Set Metric
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

local notation "U" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) (1 / 2)

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem higher_parallel_patch {l : ℝ} (hl : 0 < l)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
      tubeChordBounds F J₀ →
    ∀ {S : Set E3} {X N : Plane → E3} {x n : E3} {Q : E3 →L[ℝ] Plane},
      embedded_surface S → massStationary F S → normal_chart S x n X → x ∈ K →
      N 0 = n → ContDiffAt ℝ 1 N 0 → (∀ᶠ y in 𝓝 0, ‖N y‖ = 1) →
      (∀ᶠ y in 𝓝 0, ∀ v, ⟪N y,D X y v⟫ = 0) →
      (∀ᶠ y in 𝓝 0, Q (X y - x) = y) →
      ∃ E : Fin 2 → Plane → E3, (∀ i, Q (E i 0) = e i) ∧
        let H := fun y => mixedNormalTrace F (X y) (N y)
        let B := fun y => higherRoot (frameHessian (F (X y)) (N y) (fun i => E i y))
        ∀ᶠ y in 𝓝 0,
          (∀ i, ContDiffAt ℝ 1 (E i) y) ∧ Orthonormal ℝ (fun i => E i y) ∧
          (∀ i, ⟪N y,E i y⟫ = 0) ∧ ContDiffAt ℝ 1 H y ∧
          (∀ i j, ContDiffAt ℝ 1 (fun z => B z i j) y) ∧
          (∀ m i j, |higherCovariant (B y) (higherPartial B y) E y (Q (E m y)) i j| ≤
            M * higherSurfaceV F S (X y)) ∧
          (∀ m, |D H y (Q (E m y))| ≤ M * higherSurfaceV F S (X y)) := by
  obtain ⟨C,hC,hbound⟩ := higher_derivative_bounds_uniform hl hJ₀
  refine ⟨C + 1,by positivity,?_⟩
  intro F hb hh hf hell hjoint
    S X N x n Q hs hstat h hx hν hc hu ht hq
  let f := D X 0 ∘ e
  let E := fun i y => higherMovingFrame n f N y i
  let H := fun y => mixedNormalTrace F (X y) (N y)
  let B := fun y => higherRoot (frameHessian (F (X y)) (N y) (fun i => E i y))
  let V := fun y => higherSurfaceV F S (X y)
  have hd := hc.differentiableAt one_ne_zero
  obtain ⟨he,hperp⟩ := higher_tangent_frame h e
  obtain ⟨hE,hder⟩ := higherMovingFrame_deriv h.1 hperp hν hc
  have hE₀ (i) : E i 0 = D X 0 (e i) :=
    congrFun (higherMovingFrame_center hperp hν) i
  have hEi (i) : ContDiffAt ℝ 1 (E i) 0 := contDiffAt_pi.mp hE i
  have hz (v) : higherConnection E 0 v = 0 := by
    ext i j
    have hd' : D (E i) 0 v = -⟪D N 0 v, f i⟫ • n := by
      have hh' := hder v i
      change D (fun y => higherMovingFrame n (fun j => D X 0 (e j)) N y i) 0 v = _
      rw [fderiv_apply (hE.differentiableAt one_ne_zero)]
      exact hh'
    rw [higherConnection,Matrix.of_apply,hd',real_inner_smul_left,hE₀,hperp,mul_zero]
    rfl
  have hQ₀ (i) : Q (E i 0) = e i := by
    have hD := Q.hasFDerivAt.comp 0
      ((h.2.2.1.differentiableAt (by decide)).hasFDerivAt.sub_const x)
    have hq' := hD.unique ((hasFDerivAt_id 0).congr_of_eventuallyEq hq)
    rw [hE₀]
    exact DFunLike.congr_fun hq' _
  have hQ (i) : ‖Q (E i 0)‖ = 1 := by rw [hQ₀,(e).orthonormal.1]
  obtain ⟨hH,hB⟩ := hbound hb hh hf hell hjoint hs hstat h hx hν hc hu ht e
  have hv := higherV_eq_surface hl hb hh hf hell hs hstat h hx hν hd ht e
  dsimp only at hv hB
  have hV : ContinuousAt V 0 := by
    have hx' : x ∈ U := closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hx
    have hX : Tendsto X (𝓝 0) (𝓝[S ∩ U] (X 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨h.2.2.1.continuousAt.tendsto,
        h.2.2.2.1.and (h.2.2.1.continuousAt.eventually (isOpen_ball.eventually_mem
          (show X 0 ∈ U from h.2.1.symm ▸ hx')))⟩
    exact (continuousOn_higherSurfaceV hs hh hf (X 0)
      ⟨h.2.2.2.1.self_of_nhds,h.2.1.symm ▸ hx'⟩).tendsto.comp hX
  have hV₀ : 0 < V 0 := by
    unfold V
    rw [h.2.1, ← hv]
    exact zero_lt_one.trans_le (one_le_higherV _)
  have hcB (i j) : ContDiffAt ℝ 1 (fun z => B z i j) 0 := (hB i j).1
  have hwin := higher_derivative_window (H := H) Q hEi hz hQ hcB hH hV hV₀
    (fun i j => by unfold V; rw [h.2.1,← hv]; exact (hB i j).2)
  have he' := higherMovingFrame_near h.1 he hperp hν hc.continuousAt hu
  have hi : ∀ᶠ y in 𝓝 0, ∀ i, ContDiffAt ℝ 1 (E i) y :=
    eventually_all.mpr fun i => (hEi i).eventually (by simp)
  have hj : ∀ᶠ y in 𝓝 0, ∀ i j, ContDiffAt ℝ 1 (fun z => B z i j) y :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (hcB i j).eventually (by simp)
  refine ⟨E,hQ₀,?_⟩
  filter_upwards [hi,he',hH.eventually (by simp),hj,hwin] with y h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂.1,h₂.2,h₃,h₄,h₅⟩

end RemovableSingularityLean.OneSidedCurvature
