/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherNormalPatch
public import RemovableSingularityLean.OneSidedCurvature.HigherParallelPatch
public import RemovableSingularityLean.OneSidedCurvature.HigherWeakCodazzi
import Mathlib.Tactic.NormNum

/-!
# Weak derivatives of the shape form on an actual stationary patch

§4. Choose the coefficient constant first. Restrict the
actual stationary graph to two smaller disks where its moving frame
satisfies the full covariant bounds. The same compactly supported tests
are admissible on the original weak disk.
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

theorem higher_frame_patch {l : ℝ} (hl : 0 < l)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
      tubeChordBounds F J₀ →
    ∀ {S : Set E3} {x : E3},
      embedded_surface S → massStationary F S → x ∈ S → x ∈ ball (0 : E3) (1 / 2) →
    ∃ (X N : Plane → E3) (Q : E3 →L[ℝ] Plane) (E : Fin 2 → Plane → E3) (r R : ℝ)
      (dA : Plane → Fin 2 → Mat),
      let A := higherChartShape Q N E
      let H := fun y => mixedNormalTrace F (X y) (N y)
      let P := fun y => frameHessian (F (X y)) (N y) (fun i => E i y)
      let W := fun y => higherRoot (P y)
      0 < r ∧ r < R ∧ X 0 = x ∧ (∀ i, Q (E i 0) = e i) ∧
      (∀ y ∈ B R, ContDiffAt ℝ 2 X y ∧ ContDiffAt ℝ 1 N y ∧ ‖N y‖ = 1 ∧
        (∀ v, ⟪N y,D X y v⟫ = 0) ∧ X y ∈ S ∩ ball 0 (1 / 2) ∧ Q (X y - x) = y ∧
        (∀ V ∈ 𝓝 y, X '' V ∈ 𝓝[S] (X y)) ∧ (∀ i, ContDiffAt ℝ 1 (E i) y) ∧
        Orthonormal ℝ (fun i => E i y) ∧ (∀ i, ⟪N y,E i y⟫ = 0) ∧ ContDiffAt ℝ 1 H y ∧
        (∀ i j, ContDiffAt ℝ 1 (fun z => W z i j) y) ∧
        (∀ m i j, |higherCovariant (W y) (higherPartial W y) E y (Q (E m y)) i j| ≤
          M * higherSurfaceV F S (X y)) ∧
        (∀ m, |D H y (Q (E m y))| ≤ M * higherSurfaceV F S (X y))) ∧
      (∀ k i j, MemLp (fun x => dA x k i j) 4 (μ r) ∧
        ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B r →
        (∫ x in B r, dA x k i j * φ x) = -(∫ x in B r, A x i j * D φ x (e k))) ∧
      ∀ᵐ x ∂(μ r), ∀ m i j,
        higherCovariant (A x) (dA x) E x (Q (E m x)) i j =
          higherCovariant (A x) (dA x) E x (Q (E i x)) m j := by
  obtain ⟨M,hM,hpar⟩ := higher_parallel_patch hl hJ₀
  refine ⟨M,hM,?_⟩
  intro F hb hh hf hell hjoint
    S x hs hstat hx hx'
  obtain ⟨n,X,N,Q,t,T,h,ht,htT,hX₀,hchart,hν,hX,hN,hn,hperp,hm,hLp,hw⟩ :=
    higher_normal_patch hl hb hh hf hell hs hstat hx hx'
  have h₀ := show (0 : Plane) ∈ B T from mem_ball_self (ht.trans htT)
  have he := isOpen_ball.eventually_mem h₀
  obtain ⟨E,hQ₀,hE⟩ := hpar hb hh hf hell hjoint (Q := Q) hs hstat hchart (ball_subset_closedBall hx') hν
    (hN 0 h₀) (he.mono hn) (he.mono hperp) (he.mono fun y hy => (hm y hy).2.1)
  dsimp only at hE
  obtain ⟨R,hR,heR⟩ := Metric.mem_nhds_iff.mp
    (Filter.Eventually.and (isOpen_ball.eventually_mem (mem_ball_self ht)) hE)
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  have ht' : B R ⊆ B t := fun _ hy => (heR hy).1
  have hsub := ht'.trans (ball_subset_ball htT.le)
  have hrt := (ball_subset_ball hrR.le).trans ht'
  have hQ (y) (hy : y ∈ B R) (v) : Q (D X y v) = v := by
    have hd := Q.hasFDerivAt.comp y
      (((hX y (hsub hy)).differentiableAt (by decide)).hasFDerivAt.sub_const x)
    exact DFunLike.congr_fun (hd.unique ((hasFDerivAt_id y).congr_of_eventuallyEq
      ((isOpen_ball.eventually_mem (hsub hy)).mono fun z hz => (hm z hz).2.1))) v
  have hw' (i j) (ψ : Plane → ℝ) (hψ : ContDiff ℝ 1 ψ) (hk : HasCompactSupport ψ)
      (hu : tsupport ψ ⊆ B r) :
      (∫ y in B r, ψ y • h i j y) = -(∫ y in B r, D ψ y (e j) • D N y (e i)) := by
    have ha (y) (hy : y ∉ B r) : ψ y • h i j y = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (mt (@hu y) hy), zero_smul]
    have hb' (y) (hy : y ∉ B r) : D ψ y (e j) • D N y (e i) = 0 := by
      have hsub' : tsupport (fun z => D ψ z (e j)) ⊆ B r :=
        (tsupport_fderiv_apply_subset ℝ _).trans hu
      have hz := image_eq_zero_of_notMem_tsupport (mt (@hsub' y) hy)
      exact (congrArg (fun c : ℝ => c • D N y (e i)) hz).trans (zero_smul _ _)
    have h₁ := hw i j ψ hψ hk (hu.trans hrt)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ha y (mt (@hrt y) hy)),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => hb' y (mt (@hrt y) hy))] at h₁
    rwa [setIntegral_eq_integral_of_forall_compl_eq_zero ha,
      setIntegral_eq_integral_of_forall_compl_eq_zero hb']
  obtain ⟨dA,hweak,hcov⟩ := higher_weak_codazzi (E := E) hrR (by norm_num : (1 : ℝ≥0∞) ≤ 4)
    (fun y hy => hX y (hsub hy)) (fun y hy => hN y (hsub hy)) (fun y hy => hn y (hsub hy))
    (fun y hy => hperp y (hsub hy)) (fun i j => (hLp i j).mono_measure (Measure.restrict_mono_set _ hrt)) hw' Q hQ
    (fun i _ hy => (heR hy).2.1 i) (fun _ hy => (heR hy).2.2.1) (fun _ hy => (heR hy).2.2.2.1)
  refine ⟨X,N,Q,E,r,R,dA,hr,hrR,hX₀,hQ₀,?_,hweak,hcov⟩
  intro y hy
  have hy' := hsub hy
  obtain ⟨hyS,hyQ,hyO⟩ := hm y hy'
  exact ⟨hX _ hy',hN _ hy',hn _ hy',hperp _ hy',hyS,hyQ,hyO,(heR hy).2⟩

end RemovableSingularityLean.OneSidedCurvature
