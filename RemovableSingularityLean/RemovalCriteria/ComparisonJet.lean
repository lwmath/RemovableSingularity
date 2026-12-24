/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Parameters and the first jet on the comparison disk

§3. Assemble the moving frame, scale and graph data into one
continuous map on the closed disk. Pairing functions and inserting constant
functions are bounded linear operations in the uniform norm.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Metric

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : Plane) 1
local notation "Jet" => ℝ × E3 × (Plane →L[ℝ] E3) × Plane × ℝ × Plane

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P}

private theorem jet_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : P → E} (hf : ContDiffAt ℝ 1 f x) :
    ContDiffAt ℝ 1 (fun q => ContinuousMap.const K (f q)) x :=
  (ContinuousLinearMap.const ℝ K : E →L[ℝ] C(K, E)).contDiff.contDiffAt.comp x hf

private theorem jet_pair {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P → C(K, E)} {g : P → C(K, F)}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) :
    ContDiffAt ℝ 1 (fun q => (f q).prodMk (g q)) x := by
  let L : C(K, E) × C(K, F) →L[ℝ] C(K, E × F) :=
    { toFun := fun z => z.1.prodMk z.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := ContinuousMap.continuous_prodMk }
  exact L.contDiff.contDiffAt.comp x (hf.prodMk hg)

/-- The input of the comparison coefficients varies in C¹ with the
parameters whenever height and gradient do so in the uniform norm. -/
theorem comparison_jet {h : P → ℝ} {n : P → E3} {i : P → (Plane →L[ℝ] E3)}
    {v : P → C(K, ℝ)} {p : P → C(K, Plane)} (hh : ContDiffAt ℝ 1 h x)
    (hn : ContDiffAt ℝ 1 n x) (hi : ContDiffAt ℝ 1 i x)
    (hv : ContDiffAt ℝ 1 v x) (hp : ContDiffAt ℝ 1 p x) :
    ∃ J : P → C(K, Jet), ContDiffAt ℝ 1 J x ∧
      ∀ q y, J q y = (h q, n q, i q, y.val, v q y, p q y) := by
  let Y : C(K, Plane) := ⟨Subtype.val, continuous_subtype_val⟩
  have hY : ContDiffAt ℝ 1 (fun _ : P => Y) x := contDiffAt_const
  exact ⟨_, jet_pair (jet_const hh) (jet_pair (jet_const hn)
    (jet_pair (jet_const hi) (jet_pair hY (jet_pair hv hp)))), fun _ _ => rfl⟩

end RemovableSingularityLean.RemovalCriteria
