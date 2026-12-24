/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.StrongEquation
public import RemovableSingularityLean.RemovalCriteria.BarrierContact
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local coefficient bounds for the sliding comparison

§3. Work on a closed half ball times the unit normal sphere.
Joint C³ regularity off the zero section gives common Lipschitz bounds for
the normal Hessian and mixed trace, uniformly in the choice of disk.
These bounds and the pointwise stationarity equation rule out contact
with a positively perturbed leaf on the actual rescaled surface.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace Manifold NNReal

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "B" => ball (0 : E) 1
local notation "P₀" => B \ {(0 : E)}

variable {S : Set E} {x n w : E} {G : E → E → ℝ} {D : E → ℝ}
variable {l m M : ℝ}

private theorem slide_coefficient_smooth
    (hg : ContDiffAt ℝ 3 (Function.uncurry G) (x, n)) :
    ContDiffAt ℝ 1 (fun p : E × E =>
      (fderiv ℝ (fderiv ℝ (G p.1)) p.2, mixedNormalTrace G p.1 p.2)) (x, n) := by
  let F := fun y => fderiv ℝ (G y)
  have hc : ContDiffAt ℝ 3 (Function.uncurry fun p : E × E => G p.1) ((x, n), n) :=
    hg.comp (f := fun p : (E × E) × E => (p.1.1, p.2)) ((x, n), n)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hf : ContDiffAt ℝ 2 (Function.uncurry F) (x, n) :=
    hc.fderiv contDiffAt_snd (by norm_num)
  have hc' : ContDiffAt ℝ 2 (Function.uncurry fun p : E × E => F p.1) ((x, n), n) :=
    hf.comp (f := fun p : (E × E) × E => (p.1.1, p.2)) ((x, n), n)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hν : ContDiffAt ℝ 2 (Function.uncurry fun p : E × E =>
      fun y => gradient (G y) p.2) ((x, n), x) :=
    (toDual ℝ E).symm.contDiff.contDiffAt.comp _
      (hf.comp (f := fun p : (E × E) × E => (p.2, p.1.2)) ((x, n), x)
        (contDiffAt_snd.prodMk contDiffAt_fst.snd))
  have hd : ContDiffAt ℝ 1 (fun p : E × E =>
      fderiv ℝ (fun y => gradient (G y) p.2) p.1) (x, n) :=
    hν.fderiv contDiffAt_fst (by norm_num)
  have he (i : Fin 3) : ContDiffAt ℝ 1 (fun p : E × E =>
      ⟪b₃ i, fderiv ℝ (fun y => gradient (G y) p.2) p.1 (b₃ i)⟫) (x, n) :=
    contDiffAt_const.inner ℝ (hd.clm_apply contDiffAt_const)
  refine (hc'.fderiv contDiffAt_snd (by norm_num)).prodMk ?_
  simp only [mixedNormalTrace, Fin.sum_univ_three]
  exact ((he 0).add (he 1)).add (he 2)

/-- Simultaneous coefficient bounds for all points of the closed half ball
and all unit normals. In particular no chart or disk enters the choice of M. -/
theorem exists_slide_coefficient_bounds (m : ℝ)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry G) (y, z)) :
    ∃ M : ℝ, m ≤ M ∧ ∀ x : E, ‖x‖ ≤ 1 / 2 → ∀ n : E, ‖n‖ = 1 →
      (∀ v, fderiv ℝ (fderiv ℝ (G x)) n v v ≤ M * ‖v‖ ^ 2) ∧
      |mixedNormalTrace G x n| ≤ M ∧
      ∀ p : E, ‖p‖ ≤ 1 / 2 → leafCoefficientBounds G x p n M M := by
  let K := closedBall (0 : E) (1 / 2) ×ˢ sphere (0 : E) 1
  let F := fun p : E × E => (fderiv ℝ (fderiv ℝ (G p.1)) p.2, mixedNormalTrace G p.1 p.2)
  have hk : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hmem {y z : E} : (y, z) ∈ K ↔ ‖y‖ ≤ 1 / 2 ∧ ‖z‖ = 1 := by
    simp only [K, mem_prod, mem_closedBall, mem_sphere, dist_zero_right]
  have hc (p) (hp : p ∈ K) : ContDiffAt ℝ 1 F p := by
    obtain ⟨y, z⟩ := p
    obtain ⟨hy, hz⟩ := hmem.mp hp
    exact slide_coefficient_smooth (hg y (mem_ball_zero_iff.mpr (hy.trans_lt (by norm_num))) z
      (norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)))
  have hlip : LocallyLipschitzOn K F := by
    intro p hp
    obtain ⟨L, T, ht, hL⟩ := (hc p hp).exists_lipschitzOnWith
    exact ⟨L, T, mem_nhdsWithin_of_mem_nhds ht, hL⟩
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (f := F) hk hlip
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (f := F)
    (show ContinuousOn F K from fun p hp => (hc p hp).continuousAt.continuousWithinAt)
  let M := max m (max C L)
  have hu (x n : E) (hx : ‖x‖ ≤ 1 / 2) (hn : ‖n‖ = 1) :
      ‖fderiv ℝ (fderiv ℝ (G x)) n‖ ≤ M ∧ |mixedNormalTrace G x n| ≤ M := by
    have hh := (hC (x, n) (hmem.mpr ⟨hx, hn⟩)).trans
      ((le_max_left C (L : ℝ)).trans (le_max_right m _))
    rw [Prod.norm_def, Real.norm_eq_abs] at hh
    exact max_le_iff.mp hh
  refine ⟨M, le_max_left _ _, ?_⟩
  intro x hx n hn
  obtain ⟨hP, hH⟩ := hu x n hx hn
  refine ⟨?_, hH, ?_⟩
  · intro v
    let P := fderiv ℝ (fderiv ℝ (G x)) n
    have h := (P.le_opNorm v).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg v))
    rw [sq, ← mul_assoc]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans
      (((P v).le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))))
  · intro p hp ν hν
    have h := hL.dist_le_mul (x, n) (hmem.mpr ⟨hx, hn⟩) (p, ν) (hmem.mpr ⟨hp, hν⟩)
    rw [Prod.dist_eq, Prod.dist_eq] at h
    change max (dist (fderiv ℝ (fderiv ℝ (G x)) n) (fderiv ℝ (fderiv ℝ (G p)) ν))
      (dist (mixedNormalTrace G x n) (mixedNormalTrace G p ν)) ≤
      L * max (dist x p) (dist n ν) at h
    erw [dist_eq_norm (fderiv ℝ (fderiv ℝ (G x)) n), Real.dist_eq,
      dist_eq_norm x, dist_eq_norm n] at h
    have hL' : (L : ℝ) ≤ M := (le_max_right C _).trans (le_max_right _ _)
    have h' := max_le_iff.mp (h.trans (mul_le_mul hL'
      (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))
      (le_max_of_le_left (norm_nonneg _)) (L.coe_nonneg.trans hL')))
    exact ⟨h'.1, h'.2, (hu p ν hp hν).2⟩

private theorem slide_scale_le_half {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1 / 6)
    (hx : ‖x‖ ≤ 3) : ‖h • x‖ ≤ 1 / 2 := by
  rw [norm_smul_of_nonneg hh.le]
  exact (mul_le_mul hh' hx (norm_nonneg _) (by norm_num)).trans (by norm_num)

/-- A positive radial perturbation cannot have a zero local maximum on the
dilated surface. The starting assumptions concern the undilated integrand
and the actual stationarity of S. The only other equation concerns the disk
at the vertical projection of the putative point of contact. -/
theorem exists_stationary_contact_exclusion
    (hl : 0 < l) (hb : ∀ y ∈ B, ∀ n : E, ‖n‖ = 1 → l ≤ G y n)
    (hh : ∀ y ∈ B, ∀ (z : E) (t : ℝ), G y (t • z) = |t| * G y z)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry G) (y, z))
    (hm : 0 < m)
    (hell : ∀ y ∈ B, ∀ n : E, ‖n‖ = 1 → ∀ v, ⟪n, v⟫ = 0 →
      m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G y)) n v v) :
    ∃ τ d h₀ : ℝ, 0 < τ ∧ τ < 1 ∧ 0 < d ∧ 0 < h₀ ∧ h₀ ≤ 1 / 6 ∧
      ∀ {S : Set E} {h ε : ℝ} {w x : E} {D : E → ℝ},
        embedded_surface S → stationary (N := E) G S P₀ →
        0 < h → h ≤ h₀ → x ≠ 0 → h • x ∈ S → ‖x‖ ≤ 2 →
        ‖w‖ = 1 → (∀ y : E, ∀ t : ℝ, D (y + t • w) = D y + t) →
        ContDiffAt ℝ 2 D x → ‖fderiv ℝ D x‖ ≤ 2 → ‖fderiv ℝ (fderiv ℝ D) x‖ ≤ d →
        let p := leafPoint D w x
        ‖p‖ ≤ 3 →
        (∀ n, n = leafNormal D p ∨ n = -leafNormal D p →
          leafOperator (fun y => G (h • y)) D p n = 0) →
        0 < ε → D x + ε * (‖x‖ / 2) ^ τ = 0 →
        ¬IsLocalMaxOn (fun y => D y + ε * (‖y‖ / 2) ^ τ) ((fun y : E => h • y) ⁻¹' S) x := by
  obtain ⟨M, hmM, hbound⟩ := exists_slide_coefficient_bounds m hg
  obtain ⟨τ, d, h₀, hτ, hτ', _, hd, hh₀, hslide⟩ :=
    stationary_contact_and_sliding.{0} hm hmM (hm.le.trans hmM) (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨τ, d, min h₀ (1 / 6), hτ, hτ', hd, by positivity, min_le_right _ _, ?_⟩
  intro S h ε w x D hs hstat hpos hsmall hx hxS hx' hw ht hc hD hD' p hp hv hε hz hmax
  have hh' := hsmall.trans (min_le_right _ _)
  have hy := slide_scale_le_half hpos hh' (hx'.trans (by norm_num))
  have hyB : h • x ∈ B := mem_ball_zero_iff.mpr (hy.trans_lt (by norm_num))
  obtain ⟨n, φ, b, e, A, hφ, he, hn, hframe, hA, htrace⟩ :=
    stationary_frame_dilate hl hb hh (fun y hy z hz => (hg y hy z hz).of_le (by norm_num))
      hs hstat hpos hxS hyB
  have hnorm := hφ.1
  have hzero := hφ.2.1
  have hchart := hφ.2.2.1
  have hG : ContDiffAt ℝ 2 (G (h • x)) n := by
    have hc' := hg _ hyB n (norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero))
    exact (hc'.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp
      (f := fun z => (h • x, z)) n (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨hu, hH, hcoeff⟩ := hbound _ hy _ hnorm
  have hP := frameElliptic_of_hessian he hn (fun v hv => ⟨hell _ hyB _ hnorm v hv, hu v⟩)
  have hnow := hslide (pos := φ) (V := {(0 : Plane)}) (G := G) (ν := fun _ => n)
    (e := fun _ => e) (A := fun _ => A) (W := fun _ => D)
    hpos.le (hsmall.trans (min_le_left _ _)) (by norm_num : (0 : ℝ) < 2) hw
    (by rw [closure_singleton]; simpa only [forall_mem_singleton, hzero] using hx')
    (by simpa only [forall_mem_singleton, hzero] using hx)
    (by rw [forall_mem_singleton]; exact ⟨id, b, rfl, continuousAt_id, hchart, hframe, hA⟩)
    (by rw [forall_mem_singleton, hzero]; exact ⟨he, hnorm, hn, hh _ hyB, hG, hP, htrace, hH⟩)
    (fun _ _ => ht)
    (by
      intro _ _
      rw [forall_mem_singleton, hzero]
      exact ⟨hc, hD, hD', hcoeff _ (slide_scale_le_half hpos hh' hp), hv⟩)
  have hT : Tendsto φ (𝓝 0) (𝓝 x) := by simpa only [hzero] using hchart.continuousAt.tendsto
  have hT' := tendsto_nhdsWithin_iff.mpr ⟨hT, hφ.2.2.2.1⟩
  apply hnow.1 ε hε 1 (by constructor <;> norm_num) 0 (mem_singleton _) (by rwa [hzero])
  filter_upwards [hT'.eventually hmax] with y hy'
  rw [hzero]
  exact hy'

end RemovableSingularityLean.RemovalCriteria
