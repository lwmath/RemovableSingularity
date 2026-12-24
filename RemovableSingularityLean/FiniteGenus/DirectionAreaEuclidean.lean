/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionAreaBase
public import RemovableSingularityLean.FiniteGenus.DirectionAreaWulff
import Mathlib.Tactic.NormNum

/-!
# Finite total curvature in Euclidean coordinates

§3. Obtain the geometric integral from the same integrand used for
the stationarity test. The disk family can be defined on a smaller ball
than the ambient surface. The almost everywhere saddle count is still a
separate hypothesis.
-/

public section

open Set Metric Filter Topology MeasureTheory NormedSpace Bundle
open scoped ENNReal NNReal RealInnerProductSpace Manifold

namespace RemovableSingularityLean.FiniteGenus

open RemovalCriteria LocalGeometry

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0 : E3) 1
local notation "P₀" => B \ {(0 : E3)}
local notation "K" => closedBall (0 : E3) 1
local notation "Σ₁" => sphere (0 : E3) 1

variable {S : Set E3} {G : E3 → E3 → ℝ} {U : E3 × E3 → ℝ}
    {ρ R : ℝ}

local notation "W₀" => (S ⊓ closedBall (0 : E3) R : Set E3)
local notation "Z" => (fun e : E3 => surface_critical S 0 R (fun y => U (y, e)))
local notation "Bᵤ" => (fun e : E3 => rim_critical S 0 R (fun y => U (y, e)))
local notation "Nᵤ" => (sphereDiskNormal U)

private theorem directionError_continuous {F : E3 × E3 → E3} {x e : E3}
    (h : ContDiffAt ℝ 1 F (x, e)) (he : ‖e‖ = 1) :
    ContinuousAt (fun p : E3 × E3 => directionError (F ∘ Prod.mk p.1) p.2) (x, e) := by
  have hn : e ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have hc : ContDiffAt ℝ 1 (NormedSpace.normalize : E3 → E3) e :=
    ((contDiffAt_norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id
  have hf : ContDiffAt ℝ 1 F (x, NormedSpace.normalize e) := by
    rwa [normalize_eq_self_of_norm_eq_one he]
  have hg : ContDiffAt ℝ 1
      (Function.uncurry (fun p : E3 × E3 => (F ∘ Prod.mk p.1) ∘ NormedSpace.normalize))
      ((x, e), e) :=
    hf.comp (f := fun z : (E3 × E3) × E3 => (z.1.1, NormedSpace.normalize z.2)) ((x, e), e)
      (contDiffAt_fst.fst.prodMk (hc.comp (f := Prod.snd) ((x, e), e) contDiffAt_snd))
  have hd := (hg.fderiv contDiffAt_snd (m := 0) (by norm_num)).continuousAt
  have hd' := (hc.continuousAt_fderiv one_ne_zero).comp (x := (x, e)) continuousAt_snd
  exact (h.continuousAt.sub continuousAt_snd).norm.add (hd.sub hd').norm

private theorem gradient_ne_of_directionError {e x : E3} (he : ‖e‖ = 1)
    (herr : directionError (Nᵤ ∘ Prod.mk x) e < 1) :
    gradient (fun y => U (y, e)) x ≠ 0 := by
  intro hz
  have h : ‖Nᵤ (x, e) - e‖ < 1 := (le_add_of_nonneg_right (norm_nonneg _)).trans_lt herr
  change ‖NormedSpace.normalize (gradient (fun y => U (y, e)) x) - e‖ < 1 at h
  rw [hz, normalize_zero_eq_zero, zero_sub, norm_neg, he] at h
  exact (lt_irrefl _) h

private theorem uniform_on_disk {f : E3 × E3 → ℝ} (hρ : R < ρ) (hR : 0 < R)
    (hc : ∀ e, ‖e‖ = 1 → ∀ x ∈ ball (0 : E3) ρ, ContinuousAt f (x, e))
    (herr : ∀ e, ‖e‖ = 1 → ∀ x ∈ ball (0 : E3) ρ, f (x, e) < 1) :
    ∃ t r : ℝ, R < t ∧ t < ρ ∧ r < 1 ∧
      ∀ e, ‖e‖ = 1 → ∀ x ∈ ball (0 : E3) t, f (x, e) ≤ r := by
  obtain ⟨t, ht, ht'⟩ := exists_between hρ
  let D := closedBall (0 : E3) t ×ˢ Σ₁
  have hfc : ContinuousOn f D := by
    rintro ⟨x, e⟩ ⟨hx, he⟩
    exact (hc e (mem_sphere_zero_iff_norm.mp he) x (closedBall_subset_ball ht' hx)).continuousWithinAt
  have hk : IsCompact D := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  obtain ⟨z, hz⟩ := (show (Σ₁).Nonempty from NormedSpace.sphere_nonempty.mpr zero_le_one)
  have hne : D.Nonempty := ⟨(0, z), mem_closedBall_self (hR.trans ht).le, hz⟩
  obtain ⟨⟨y, d⟩, ⟨hy, hd⟩, hm⟩ := hk.exists_isMaxOn hne hfc
  have hu : ‖d‖ = 1 := mem_sphere_zero_iff_norm.mp hd
  refine ⟨t, f (y, d), ht, ht', herr d hu y (closedBall_subset_ball ht' hy), ?_⟩
  intro e he x hx
  have hb : (x, e) ∈ D := ⟨ball_subset_closedBall hx, mem_sphere_zero_iff_norm.mpr he⟩
  exact hm hb

/-- On a slightly smaller ambient ball, pointwise strict closeness
suffices for a uniform inverse estimate. -/
theorem uniform_directionError {F : E3 × E3 → E3}
    (hρ : R < ρ) (hR : 0 < R)
    (hF : ∀ e, ‖e‖ = 1 → ∀ x ∈ ball (0 : E3) ρ, ContDiffAt ℝ 1 F (x, e))
    (herr : ∀ e, ‖e‖ = 1 → ∀ x ∈ ball (0 : E3) ρ, directionError (F ∘ Prod.mk x) e < 1) :
    ∃ t r : ℝ, R < t ∧ t < ρ ∧ r < 1 ∧
      ∀ e, ‖e‖ = 1 → ∀ x ∈ ball (0 : E3) t, directionError (F ∘ Prod.mk x) e ≤ r := by
  exact uniform_on_disk (f := fun p => directionError (F ∘ Prod.mk p.1) p.2)
    hρ hR (fun e he x hx => directionError_continuous (hF e he x hx) he) herr

/-- A compact Euclidean chart with pointwise strict ellipticity suffices.
All quantitative integrand bounds and the finite-area estimate are derived
on this chart. The conclusion includes the area normalization π/4. -/
theorem integrable_gapBaseCurvature_sq_of_chart
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hρ : R < ρ) (hR : 0 < R) (hR1 : R < 1) (hreg : regular_radius S 0 R)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), G y (t • z) = |t| * G y z)
    (hg : ∀ x ∈ K, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry G) (x, z))
    (hpos : ∀ x ∈ K, ∀ n : E3, ‖n‖ = 1 → 0 < G x n)
    (hell : ∀ x ∈ K, ∀ n : E3, ‖n‖ = 1 → ∀ v, ⟪n, v⟫ = 0 → v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (G x)) n v v)
    (hstat : stationary (N := E3) G S P₀)
    (hu : ∀ e, ‖e‖ = 1 → ∀ x ∈ W₀, DifferentiableAt ℝ U (x, e))
    (hN : ∀ e, ‖e‖ = 1 → ∀ x ∈ ball (0 : E3) ρ, ContDiffAt ℝ 1 Nᵤ (x, e))
    (herr : ∀ e, ‖e‖ = 1 → ∀ x ∈ ball (0 : E3) ρ, directionError (Nᵤ ∘ Prod.mk x) e < 1)
    (g₀ : ℕ)
    (hcount : ∀ᵐ e ∂(μH[2] : Measure E3).restrict Σ₁,
      (Z e).Finite ∧ (Z e).ncard ≤ 6 * g₀ + 6 * (Bᵤ e).ncard) :
    IntegrableOn (fun x => gapBaseCurvature S x ^ 2) W₀ μH[2] ∧
      IntegrableOn (fun x => gapBaseCurvature S x ^ 2) W₀ (surfaceMeasure E3) := by
  have hg' (x) (hx : x ∈ B) (z) (hz : z ≠ 0) := hg x (ball_subset_closedBall hx) z hz
  obtain ⟨m, L, hm, hmL, h⟩ := compact_wulff_bounds
    (fun x hx z hz => hg x hx z (norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero))) hpos hell
  have hb (x) (hx : x ∈ B) (n) (hn : ‖n‖ = 1) := h x (ball_subset_closedBall hx) n hn
  have harea := window_area_of_wulff hs hp.1 hstat hR1 hm hmL hh hg'
    (fun x hx n hn => (hb x hx n hn).1)
    (fun x hx n hn v hv => ((hb x hx n hn).2.1 v hv).1)
    (fun x hx n hn => (hb x hx n hn).2.2)
  obtain ⟨t, r, ht, ht', hr, hr'⟩ := uniform_directionError hρ hR hN herr
  have hc := integrable_gapBaseCurvature_sq_of_area ht hs hp hR1 hR hR1 hreg harea
    hm (hm.trans_le hmL) (fun x hx n hn => (hb x hx n hn).1.1) hh
    (fun x hx z hz => (hg' x hx z hz).of_le (by norm_num))
    (fun x hx n hn => (hb x (closedBall_subset_ball hR1 hx.2) n hn).2.1)
    hstat hu
    (fun e he x hx => gradient_ne_of_directionError he (herr e he x (ball_subset_ball ht'.le hx)))
    (fun e he x hx => hN e he x (ball_subset_ball ht'.le hx)) hr hr' g₀ hcount
  refine ⟨hc, ?_⟩
  rw [IntegrableOn, surfaceMeasure, Measure.restrict_smul]
  exact Integrable.smul_measure hc (by finiteness)

private theorem euclidean_integrand_smooth (hG : elliptic_integrand (N := E3) G)
    {x z : E3} (hz : z ≠ 0) :
    ContDiffAt ℝ 3 (Function.uncurry G) (x, z) := by
  let F : E3 × E3 → TangentBundle I₃ E3 := fun q => ⟨q.1, q.2⟩
  have hF : ContMDiffAt 𝓘(ℝ, E3 × E3) (I₃).tangent 3 F (x, z) := by
    refine contMDiffAt_totalSpace_iff.mpr ⟨contDiffAt_fst.contMDiffAt, ?_⟩
    have hc : ContDiffAt ℝ 3 (Prod.snd : E3 × E3 → E3) (x, z) := contDiffAt_snd
    convert! hc.contMDiffAt with q
    simp [F]
    rfl
  exact contMDiffAt_iff_contDiffAt.mp ((hG.2.1 x z hz).comp (x, z) hF)

/-- The Euclidean specialization of the project's elliptic-integrand
assumption gives the entire curvature estimate without a separate
power-growth or derivative bound. -/
theorem integrable_gapBaseCurvature_sq_of_saddle_count
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hρ : R < ρ) (hR : 0 < R) (hR1 : R < 1) (hreg : regular_radius S 0 R)
    (hG : elliptic_integrand (N := E3) G)
    (hstat : stationary (N := E3) G S P₀)
    (hu : ∀ e, ‖e‖ = 1 → ∀ x ∈ W₀, DifferentiableAt ℝ U (x, e))
    (hN : ∀ e, ‖e‖ = 1 → ∀ x ∈ ball (0 : E3) ρ, ContDiffAt ℝ 1 Nᵤ (x, e))
    (herr : ∀ e, ‖e‖ = 1 → ∀ x ∈ ball (0 : E3) ρ, directionError (Nᵤ ∘ Prod.mk x) e < 1)
    (g₀ : ℕ)
    (hcount : ∀ᵐ e ∂(μH[2] : Measure E3).restrict Σ₁,
      (Z e).Finite ∧ (Z e).ncard ≤ 6 * g₀ + 6 * (Bᵤ e).ncard) :
    IntegrableOn (fun x => gapBaseCurvature S x ^ 2) W₀ μH[2] ∧
      IntegrableOn (fun x => gapBaseCurvature S x ^ 2) W₀ (surfaceMeasure E3) := by
  refine integrable_gapBaseCurvature_sq_of_chart hs hp hρ hR hR1 hreg
    (fun x _ => hG.1 x) (fun x _ z hz => euclidean_integrand_smooth hG hz)
    (fun x _ n hn => hG.pos x (show n ≠ 0 from norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)))
    ?_ hstat hu hN herr g₀ hcount
  intro x hx n hn v hv hv'
  exact hG.hessian_pos x ((norm_tangentSpace_vectorSpace (x := x) (v := n)).trans hn) hv hv'

end RemovableSingularityLean.FiniteGenus
