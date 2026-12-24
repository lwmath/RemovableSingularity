/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassWeightedWindow
public import RemovableSingularityLean.OneSidedCurvature.UnweightedUniform
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# From the weighted tail to the inverse moment

§4. Choose an intermediate compact window and a
positive radius before the surface. The constant test then leaves
only the higher-integrability inequality in the inverse moment bound.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

open MeasureTheory

local notation "B" => ball (0 : E3) 1
local notation "O" => ball (0 : E3) (1 / 4)

variable {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
  {L U : Set E3} {d : ℝ}

include hl hb hh hf hell in
theorem mass_weighted_interior {s : ℝ} (hs : 2 < s) (hL : IsCompact L)
    (ho : IsOpen U) (hu : L ⊆ U ∩ O) (hd : 0 < d) :
    ∃ (K : Set E3) (A a : ℝ), IsCompact K ∧ L ⊆ K ∧ K ⊆ U ∩ O ∧ 0 < A ∧ 0 < a ∧
      ∀ {S V : Set E3}, embedded_surface S → massStationary F S →
      proper_in S U → S ∩ V ⊆ L → ∀ t ∈ Ioc 0 a,
      ∀ w : E3 → ℝ, (∀ y ∈ S ∩ K, ContDiffWithinAt ℝ 1 w S y) →
        (∫⁻ y in {x ∈ S ∩ V | cappedRadius S d x < t},
          ENNReal.ofReal (|w y| ^ s) ∂surfaceMeasure E3) ≤
          ENNReal.ofReal (A * t ^ s) * ∫⁻ y in S ∩ K, massEnergy S s w y ∂surfaceMeasure E3 := by
  obtain ⟨A,τ,hA,hτ,h⟩ := mass_weighted_window hl hb hh hf hell hs
  obtain ⟨r,hr,hru⟩ := hL.exists_cthickening_subset_open (ho.inter isOpen_ball) hu
  refine ⟨cthickening r L, A, min (r/3) (min d τ), hL.cthickening, ?_, hru,
    hA, lt_min (by positivity) (lt_min hd hτ), ?_⟩
  · intro x hx
    exact closedBall_subset_cthickening hx r (mem_closedBall_self hr.le)
  intro S V hS hstat hp hV t ht w hw
  obtain ⟨ht',htd,htτ⟩ := show t ≤ r / 3 ∧ t ≤ d ∧ t ≤ τ by
    simpa only [le_min_iff] using ht.2
  exact h hS hstat hp ho hL.cthickening hru
    (fun x hx => (closedBall_subset_closedBall (by linarith only [ht'] : 3*t ≤ r)).trans
      (closedBall_subset_cthickening (hV hx) r)) ht.1 htd htτ w hw

include hl hb hh hf hell in
/-- The right side is over the whole working region. The same threshold
works for every patch and weight with these fixed data. -/
theorem mass_tail_on {s : ℝ} (hs : 2 < s) (hL : IsCompact L)
    (ho : IsOpen U) (hu : L ⊆ U ∩ O) (hd : 0 < d) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ {S V : Set E3},
      embedded_surface S → stationary F S U → proper_in S U → S ∩ V ⊆ L →
      ∀ w : E3 → ℝ, (∀ y ∈ S, ContDiffWithinAt ℝ 1 w S y) →
        (∫⁻ y in {x ∈ S ∩ V | cappedRadius S d x < t},
          ENNReal.ofReal (|w y| ^ s) ∂surfaceMeasure E3) ≤
          ENNReal.ofReal (A * t ^ s) * ∫⁻ y in S ∩ U, massEnergy S s w y ∂surfaceMeasure E3 := by
  obtain ⟨K,A,a,_,_,hku,hA,ha,h⟩ := mass_weighted_interior hl hb hh hf hell hs hL ho hu hd
  refine ⟨A,hA,?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with t ht ht'
  intro S V hS hstat hp hV w hw
  refine (h hS (.of_open ho hp.1 hstat) hp hV t ⟨ht,(show t < a from ht').le⟩ w
    (fun x hx => hw x hx.1)).trans ?_
  exact mul_le_mul_right (lintegral_mono_set
    (inter_subset_inter_right _ (hku.trans inter_subset_left))) _

include hl hb hh hf hell in
theorem unweighted_of_higher (hL : IsCompact L) (ho : IsOpen U) (hu : L ⊆ U ∩ O)
    (hd : 0 < d) {η₀ η₁ D : ℝ} (hη : 0 < η₀) (hη' : η₀ < η₁) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S V : Set E3},
      let q := 2 + η₁
      let κ := gapBaseCurvature S
      let μ := surfaceMeasure E3
      embedded_surface S → massStationary F S → proper_in S U → S ∩ V ⊆ L →
      (∀ u : E3 → ℝ, ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ U → (∀ x, 0 ≤ u x) →
        (∫⁻ x in S ∩ U, ENNReal.ofReal ((1 + κ x) ^ q * u x ^ q) ∂μ) ≤
          ENNReal.ofReal D * (∫⁻ x in S ∩ U,
            ENNReal.ofReal (‖gapBaseGradient S u x‖ ^ q + u x ^ q) ∂μ)) →
      (∫⁻ x in S ∩ V, ENNReal.ofReal (cappedRadius S d x ^ (-(2 + η₀))) ∂μ) ≤
        ENNReal.ofReal C * μ (S ∩ U) := by
  obtain ⟨K,A,a,hk,hLK,hku,hA,ha,htail⟩ :=
    mass_weighted_interior hl hb hh hf hell (show 2 < 2 + η₁ by linarith) hL ho hu hd
  obtain ⟨C,hC,h⟩ := unweighted_uniform hk ho (hku.trans inter_subset_left) hη hη' ha hA.le hD
  refine ⟨C,hC,?_⟩
  intro S V q κ μ hS hstat hp hV hhi
  refine h hS hp hd (fun _ hx => ⟨hx.1,hLK (hV hx)⟩) hhi ?_
  intro t ht
  have H := htail hS hstat hp hV t ht (fun _ => 1) (fun _ _ => contDiffWithinAt_const)
  rw [setLIntegral_const,abs_one,Real.one_rpow,ENNReal.ofReal_one,one_mul] at H
  exact H

end RemovableSingularityLean.OneSidedCurvature
