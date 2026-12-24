/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFramePatch
public import RemovableSingularityLean.OneSidedCurvature.HigherPatchEntries
public import RemovableSingularityLean.OneSidedCurvature.HigherWeakDefect
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The first-order curvature inequality on stationary patches

§4. All constants precede the surface and center. The
local radius can depend on both. The entries are continuous, with
actual weak L⁴ derivatives in this chart, and their covariant defect
satisfies the squared estimate almost everywhere.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open InnerProductSpace Set Metric MeasureTheory Filter Topology LocalGeometry FiniteGenus RemovalCriteria
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "U" => ball (0 : E3) 1
local notation "B" => ball (0 : Plane)

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "μ" => fun t : ℝ => volume.restrict (B t)

theorem higher_stationary_defect {l : ℝ} (hl : 0 < l)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ L C : ℝ, 0 < L ∧ 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
      tubeChordBounds F J₀ →
    ∀ {S : Set E3} {x : E3},
      embedded_surface S → massStationary F S → x ∈ S → x ∈ ball (0 : E3) (1 / 2) →
    ∃ (X N : Plane → E3) (Q : E3 →L[ℝ] Plane) (E : Fin 2 → Plane → E3) (r R : ℝ)
      (dT : Plane → Fin 2 → Mat),
      let A := higherChartShape Q N E
      let H := fun y => mixedNormalTrace F (X y) (N y)
      let P := fun y => frameHessian (F (X y)) (N y) (fun i => E i y)
      let T := fun y => higherTensor (P y) (A y) (H y)
      0 < r ∧ r < R ∧ X 0 = x ∧ (∀ i, Q (E i 0) = e i) ∧
      (∀ y ∈ B R, ContDiffAt ℝ 2 X y ∧ ContDiffAt ℝ 1 N y ∧ ‖N y‖ = 1 ∧
        (∀ v, ⟪N y,D X y v⟫ = 0) ∧ X y ∈ S ∩ ball 0 (1 / 2) ∧ Q (X y - x) = y ∧
        (∀ V ∈ 𝓝 y, X '' V ∈ 𝓝[S] (X y)) ∧ (∀ i, ContDiffAt ℝ 1 (E i) y) ∧
        Orthonormal ℝ (fun i => E i y) ∧ (∀ i, ⟪N y,E i y⟫ = 0) ∧
        (P y).IsSymm ∧ frameElliptic l L (P y) ∧
        T y = !![T y 0 0, T y 0 1; T y 0 1, -T y 0 0] ∧
        higherV (T y) = higherSurfaceV F S (X y) ∧
        (∀ i j, |A y i j| ≤ L * higherV (T y))) ∧
      (∀ i j, ContinuousOn (fun y => T y i j) (B R)) ∧
      (∀ k i j, MemLp (fun x => dT x k i j) 4 (μ r) ∧
        ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B r →
        (∫ x in B r, dT x k i j * φ x) = -(∫ x in B r, T x i j * D φ x (e k))) ∧
      ∀ᵐ x ∂(μ r),
        let v := fun m => Q (E m x)
        let w := fun m => higherConnection E x (v m) 0 1
        let a := T x 0 0
        let b := T x 0 1
        let X := higherComponents v (fun k => dT x k 0 0) - (2*b) • w
        let Y := higherComponents v (fun k => dT x k 0 1) + (2*a) • w
        higherSq (higherDefect (P x) X Y) ≤ C * higherV (T x)^4 := by
  obtain ⟨L,hL,hentries⟩ := higher_patch_entries_uniform hl hJ₀
  obtain ⟨D₀,hD,hframe⟩ := higher_frame_patch hl hJ₀
  let M := max L D₀
  have hm : 0 < M := hL.trans_le (le_max_left _ _)
  refine ⟨L,2 * (4 * M * (8 * M^3 + M))^2,hL,by positivity,?_⟩
  intro F hb hh hf hell hjoint
    S x hs hstat hx hx'
  obtain ⟨X,N,Q,E,r,R,dA,hr,hrR,h₀,hQ₀,h,hweak,hcov⟩ := hframe hb hh hf hell hjoint hs hstat hx hx'
  let A := higherChartShape Q N E
  let H := fun y => mixedNormalTrace F (X y) (N y)
  let P := fun y => frameHessian (F (X y)) (N y) (fun i => E i y)
  let W := fun y => higherRoot (P y)
  let T := fun y => higherTensor (P y) (A y) (H y)
  have he (y) (hy : y ∈ B R) : (P y).IsSymm ∧ frameElliptic l L (P y) ∧
      T y = !![T y 0 0, T y 0 1; T y 0 1, -T y 0 0] ∧
      higherV (T y) = higherSurfaceV F S (X y) ∧
      (∀ i j, |W y i j| ≤ L) ∧ (∀ i j, |A y i j| ≤ L * higherV (T y)) := by
    obtain ⟨hX,hN,_,_,hyS,_,hyO,_,he,hp,_⟩ := h y hy
    have hu := isOpen_ball.eventually_mem hy
    refine hentries hb hh hf hell hjoint (x := x) (Q := Q) hs hstat (ball_subset_closedBall hyS.2)
      (hu.mono fun z hz => (h z hz).2.2.2.2.1.1) hX hN
      (hu.mono fun z hz => (h z hz).2.2.1) (hu.mono fun z hz => (h z hz).2.2.2.1)
      (hu.mono fun z hz => (h z hz).2.2.2.2.2.1) ?_ he hp
    filter_upwards [hyO _ (isOpen_ball.mem_nhds hy)] with z hz
    obtain ⟨a,ha,rfl⟩ := hz
    rw [(h a ha).2.2.2.2.2.1]
  have hd (i y) (hy : y ∈ B R) : ContDiffAt ℝ 1 (E i) y := (h y hy).2.2.2.2.2.2.2.1 i
  have ha (i j y) (hy : y ∈ B R) : ContinuousAt (fun z => A z i j) y :=
    (((h y hy).2.1.continuousAt_fderiv one_ne_zero).clm_apply
      (Q.continuous.continuousAt.comp (hd i y hy).continuousAt)).inner (hd j y hy).continuousAt
  have hw (i j y) (hy : y ∈ B R) : ContDiffAt ℝ 1 (fun z => W z i j) y :=
    (h y hy).2.2.2.2.2.2.2.2.2.2.2.1 i j
  have hh' (y) (hy : y ∈ B R) : ContDiffAt ℝ 1 H y := (h y hy).2.2.2.2.2.2.2.2.2.2.1
  have hsub := closedBall_subset_ball (x := (0 : Plane)) hrR
  obtain ⟨dT,ht,hdef⟩ := higher_weak_defect (P := P) hrR (by norm_num : (1 : ℝ≥0∞) ≤ 4)
    hm.le Q hd (fun y hy => (h y hy).2.2.2.2.2.2.2.2.1)
    (fun i j y hy => (ha i j y (hsub hy)).continuousWithinAt)
    (fun i j y hy => hw i j y (hsub hy)) (fun y hy => hh' y (hsub hy)) hweak hcov
    (fun y hy => (he y (ball_subset_ball hrR.le hy)).2.2.1) (by
      intro y hy B' V
      have hy' := ball_subset_ball hrR.le hy
      obtain ⟨_,_,_,hv,hb',ha'⟩ := he y hy'
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hc,hH⟩ := h y hy'
      have hn : 0 ≤ V := Real.sqrt_nonneg _
      have hVL := mul_le_mul_of_nonneg_right (show L ≤ M from le_max_left _ _) hn
      have hVD : D₀ * higherSurfaceV F S (X y) ≤ M * V :=
        (congrArg (D₀ * ·) hv.symm).le.trans
          (mul_le_mul_of_nonneg_right (show D₀ ≤ M from le_max_right _ _) hn)
      exact ⟨fun i j => (hb' i j).trans (le_max_left _ _),fun i j => (ha' i j).trans hVL,
        fun m i j => (hc m i j).trans hVD,fun m => (hH m).trans hVD⟩)
  refine ⟨X,N,Q,E,r,R,dT,hr,hrR,h₀,hQ₀,?_,?_,ht,hdef⟩
  · intro y hy
    obtain ⟨hX,hN,hn,ht,hyS,hq,ho,hd,hor,hperp,_⟩ := h y hy
    obtain ⟨hsym,hyp,hmat,hv,_,hA⟩ := he y hy
    exact ⟨hX,hN,hn,ht,hyS,hq,ho,hd,hor,hperp,hsym,hyp,hmat,hv,hA⟩
  intro i j y hy
  have hmul (k) : ContinuousAt (fun z => (W z * A z) i k) y := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hw i 0 y hy).continuousAt.mul (ha 0 k y hy)).add
      ((hw i 1 y hy).continuousAt.mul (ha 1 k y hy))
  apply ContinuousAt.continuousWithinAt
  change ContinuousAt (fun z => (W z * A z * W z + (H z / 2) • (1 : Mat)) i j) y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  apply ContinuousAt.add
  · simp only [Matrix.mul_apply, Fin.sum_univ_two] at hmul ⊢
    exact ((hmul 0).mul (hw 0 j y hy).continuousAt).add ((hmul 1).mul (hw 1 j y hy).continuousAt)
  · exact ((hh' y hy).continuousAt.div_const _).mul continuousAt_const

end RemovableSingularityLean.OneSidedCurvature
