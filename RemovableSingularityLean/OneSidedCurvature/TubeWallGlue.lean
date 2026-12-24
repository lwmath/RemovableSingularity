/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallTruncate
import Mathlib.Data.Set.Piecewise
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Positivity

/-!
# Gluing the truncated wall height to a constant

§4. At boundary points the original height exceeds the
cutoff, so the truncated height and flux agree locally with the
constant extension and zero flux.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem tube_wall_glue_congr {l K : ℝ} {y : Plane} {v u : Plane → ℝ}
    {Z X : Plane → Plane →L[ℝ] ℝ} (hv : v =ᶠ[𝓝 y] u) (hZ : Z =ᶠ[𝓝 y] X)
    (h : 0 < u y ∧ ContDiffAt ℝ 1 u y ∧ ContDiffAt ℝ 1 X y ∧
      ‖X y‖ ≤ K * (|u y| + ‖gradient u y‖) ∧
      l * ‖gradient u y‖ ^ 2 ≤ X y (gradient u y) + K * |u y| * ‖gradient u y‖ ∧
      wallDiv X y ≤ K * (|u y| + ‖gradient u y‖)) :
    0 < v y ∧ ContDiffAt ℝ 1 v y ∧ ContDiffAt ℝ 1 Z y ∧
      ‖Z y‖ ≤ K * (|v y| + ‖gradient v y‖) ∧
      l * ‖gradient v y‖ ^ 2 ≤ Z y (gradient v y) + K * |v y| * ‖gradient v y‖ ∧
      wallDiv Z y ≤ K * (|v y| + ‖gradient v y‖) := by
  have hd : wallDiv Z y = wallDiv X y := by
    refine Finset.sum_congr rfl fun j _ => ?_
    let b := EuclideanSpace.basisFun (Fin 2) ℝ j
    have he : (fun z => Z z b) =ᶠ[𝓝 y] fun z => X z b :=
      hZ.mono fun z hz => congrArg (fun L : Plane →L[ℝ] ℝ => L b) hz
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L b) he.fderiv_eq
  rw [hv.eq_of_nhds,hZ.eq_of_nhds,hv.gradient_eq,hd]
  exact ⟨h.1,h.2.1.congr_of_eventuallyEq hv,h.2.2.1.congr_of_eventuallyEq hZ,h.2.2.2⟩

theorem tube_wall_glue {l K a : ℝ} (hl : 0 < l) (hK : 0 < K) (ha : 0 < a)
    {D A : Set Plane} {g : Plane → ℝ} {X : Plane → Plane →L[ℝ] ℝ} (ho : IsOpen A)
    (h : ∀ y ∈ A, 0 < g y ∧ ContDiffAt ℝ 1 g y ∧ ContDiffAt ℝ 1 X y ∧
      ‖X y‖ ≤ K * (|g y| + ‖gradient g y‖) ∧
      l * ‖gradient g y‖ ^ 2 ≤ X y (gradient g y) + K * |g y| * ‖gradient g y‖ ∧
      |wallDiv X y| ≤ K * (|g y| + ‖gradient g y‖))
    (hb : ∀ y ∈ frontier A ∩ D, ContinuousAt g y ∧ a < g y) :
    let K' := K + 3 * K ^ 2 / (2 * l)
    ∃ (v : Plane → ℝ) (Z : Plane → Plane →L[ℝ] ℝ),
      (∀ y ∈ D, 0 < v y ∧ ContDiffAt ℝ 1 v y ∧ ContDiffAt ℝ 1 Z y ∧
        ‖Z y‖ ≤ K' * (|v y| + ‖gradient v y‖) ∧
        l * ‖gradient v y‖ ^ 2 ≤ Z y (gradient v y) + K' * |v y| * ‖gradient v y‖ ∧
        wallDiv Z y ≤ K' * (|v y| + ‖gradient v y‖)) ∧
      (∀ y ∈ A, v y ≤ g y) ∧ ∀ y ∈ D, y ∉ A → v y = a / 3 := by
  classical
  intro K'
  let u := tubeWallPlateau a ∘ g
  let Y := fun z => deriv (tubeWallPlateau a) (g z) • X z
  let v := A.piecewise u (fun _ => a / 3)
  let Z := A.piecewise Y (fun _ => 0)
  refine ⟨v,Z,?_,?_,fun y _ hy => piecewise_eq_of_notMem _ _ _ hy⟩
  · intro y hy
    by_cases hm : y ∈ A
    · have hv : v =ᶠ[𝓝 y] u := (ho.eventually_mem hm).mono fun _ hz =>
        piecewise_eq_of_mem _ _ _ hz
      have hZ : Z =ᶠ[𝓝 y] Y := (ho.eventually_mem hm).mono fun _ hz =>
        piecewise_eq_of_mem _ _ _ hz
      exact tube_wall_glue_congr hv hZ (tube_wall_truncate hl hK ha (h y hm))
    have he : ∀ᶠ z in 𝓝 y, z ∈ A → a ≤ g z := by
      by_cases hc : y ∈ closure A
      · obtain ⟨hg,ht⟩ := hb y ⟨by rw [ho.frontier_eq]; exact ⟨hc,hm⟩,hy⟩
        exact (hg.eventually (lt_mem_nhds ht)).mono fun _ hz _ => hz.le
      exact (isClosed_closure.isOpen_compl.eventually_mem hc).mono fun _ hz hz' =>
        False.elim (hz (subset_closure hz'))
    have hc : ∀ᶠ z in 𝓝 y, v z = a / 3 ∧ Z z = 0 := by
      filter_upwards [he] with z hz
      by_cases hA : z ∈ A
      · obtain ⟨ht,hd⟩ := tube_wall_plateau_flat ha (hz hA)
        simp [v,Z,u,Y,hA,ht,hd]
      simp [v,Z,hA]
    have hv : v =ᶠ[𝓝 y] (fun _ => a / 3) := hc.mono fun _ hz => hz.1
    have hZ : Z =ᶠ[𝓝 y] (fun _ => 0) := hc.mono fun _ hz => hz.2
    refine tube_wall_glue_congr hv hZ ⟨by positivity,contDiffAt_const,contDiffAt_const,?_⟩
    have hK' : 0 < K' := by unfold K'; positivity
    simp [gradient_fun_const,wallDiv]
    positivity
  intro y hy
  rw [show v y = u y from piecewise_eq_of_mem _ _ _ hy]
  exact (tube_wall_plateau_bounds ha (h y hy).1).2.1

end RemovableSingularityLean.OneSidedCurvature
