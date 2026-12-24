/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialCovectorC1
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The angular covector at the puncture

§7. Freezing only the position preserves the angular
derivative. The normal and the frame still vary along the surface.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "D" => fderiv ℝ
local notation "Cov" => E3 →L[ℝ] ℝ

/-- Freeze the first argument of a covector on the frame bundle. -/
@[expose] noncomputable def radialAtOrigin (B : Data → Cov) (p : Data) : Cov :=
  B ((0,p.1.2),p.2)

/-- The coefficient of dN before multiplication by the surface test. -/
@[expose] noncomputable def radialCovector (N e : E3 → E3) (B : Data → Cov)
    (y : E3) : Cov := radialSpeed N y^2 • B ((0,N y),fluxOrientedFrame (N y) (e y))

theorem radial_origin_bounds {B : Data → Cov} (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (radialAtOrigin B) ∧ ∃ M : ℝ, 0 < M ∧
      ∀ p : Data, ((0,p.1.2),p.2) ∈ fluxFrames →
        ‖radialAtOrigin B p‖ ≤ M ∧ ‖D (radialAtOrigin B) p‖ ≤ M := by
  let L : Data →L[ℝ] Data :=
    (((0 : Data →L[ℝ] E3).prod ((ContinuousLinearMap.snd ℝ E3 E3).comp
      (ContinuousLinearMap.fst ℝ (E3 × E3) (Fin 2 → E3)))).prod
      (ContinuousLinearMap.snd ℝ (E3 × E3) (Fin 2 → E3)))
  obtain ⟨A,hA⟩ := flux_frames_compact.exists_bound_of_continuousOn hB.continuous.continuousOn
  obtain ⟨C,hC⟩ := flux_frames_compact.exists_bound_of_continuousOn
    (hB.continuous_fderiv (by simp)).continuousOn
  have he : radialAtOrigin B = B ∘ L := rfl
  rw [he]
  refine ⟨hB.comp L.contDiff,1+|A|+|C| * ‖L‖,by positivity,?_⟩
  intro p hp
  have ha := hA (L p) hp
  have hc := hC (L p) hp
  constructor
  · exact ha.trans ((le_abs_self A).trans (by linarith only [show 0 ≤ |C| * ‖L‖ by positivity]))
  rw [fderiv_comp _ (hB.differentiable (by simp) _) L.differentiableAt,L.fderiv]
  exact ((D B (L p)).opNorm_comp_le L).trans
    ((mul_le_mul_of_nonneg_right (hc.trans (le_abs_self C)) (norm_nonneg _)).trans
      (le_add_of_nonneg_left (by positivity)))

theorem radial_covector_eq {S : Set E3} {n N e : E3 → E3} {x : E3} (B : Data → Cov)
    (hx : x ≠ 0) (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y))
    (he : ∀ y ∈ S, ‖e y‖ = 1 ∧ ⟪N y,e y⟫ = 0)
    (hγ : ∀ y ∈ S, radialSpeed N y • (‖y‖ • tubeCross (N y) (e y)) = tubeCross (N y) y)
    (hN : N =ᶠ[𝓝[S] x] n) :
    radialCovector N e B =ᶠ[𝓝[S] x] radialChartCovector n (radialAtOrigin B) := by
  filter_upwards [self_mem_nhdsWithin,hN,mem_nhdsWithin_of_mem_nhds
    (eventually_ne_nhds hx)] with y hy hyN hy'
  have hu := (hn y hy).1
  have hd : radialSpeedSq n y = radialSpeed N y^2 := by
    unfold radialSpeedSq
    rw [← hyN,(radial_speed_sq (n := N) hy' hu).2]
  rw [radialCovector,radialChartCovector,hd]
  rcases (show 0 ≤ radialSpeed N y from Real.sqrt_nonneg _).eq_or_lt with h|h
  · simp [← h]
  have hr := (radial_chart_eq (n := N) (e := e) hy' hu (he y hy).1 (he y hy).2 (hγ y hy) h).2
  change _ = _ • B ((0,n y),fun i => radialChart n i y)
  simp only [radialChart,← hyN]
  exact congrArg (fun E => radialSpeed N y^2 • B ((0,N y),E)) hr.symm

theorem radial_covector_smooth {S : Set E3} {N e : E3 → E3} {B : Data → Cov}
    (hB : ContDiff ℝ ∞ B) (hs : embedded_surface S) (h₀ : (0:E3) ∉ S)
    (hc : ContinuousOn N S) (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y))
    (he : ∀ y ∈ S, ‖e y‖ = 1 ∧ ⟪N y,e y⟫ = 0)
    (hγ : ∀ y ∈ S, radialSpeed N y • (‖y‖ • tubeCross (N y) (e y)) = tubeCross (N y) y) :
    ContDiffOn ℝ 1 (radialCovector N e B) S := by
  obtain ⟨hB',M,hM,hb⟩ := radial_origin_bounds hB
  intro x hx
  obtain ⟨g,hg,hN⟩ := flux_normal_chart hs hx (hc x hx)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using hn y hy)
  have hx' : x ≠ 0 := fun h => h₀ (h ▸ hx)
  have h := gap_local_normal_eventually hg
  have hu := radial_covector_c1 hB' hM.le hb hx' (h.mono fun _ hy => hy.2.1)
    h.self_of_nhds.1
  exact hu.contDiffWithinAt.congr_of_eventuallyEq_of_mem (radial_covector_eq B hx' hn he hγ hN) hx

end RemovableSingularityLean.StableRemoval
