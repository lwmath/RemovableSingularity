/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonOperator
public import RemovableSingularityLean.RemovalCriteria.ComparisonJet
import RemovableSingularityLean.RemovalCriteria.ComparisonEvaluation
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Substitution of the comparison disk jet in the coefficients

§3. At scale zero and zero slope the only evaluation point of the
integrand is (0,n). A C¹ first jet into the uniform norm gives C¹
coefficient maps near this parameter, without a fourth derivative of F.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : Plane) 1
local notation "Frame" => (Plane →L[ℝ] E3)
local notation "Jet" => (ℝ × E3 × Frame × Plane × ℝ × Plane)

/-- The extra displacement `r` will be `h * t` for the whole height interval. -/
theorem comparison_shift_substitution {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : E3 → E3 → ℝ} {x : P} {h r : P → ℝ} {n : P → E3} {i : P → Frame}
    {v : P → C(K, ℝ)} {p : P → C(K, Plane)} (hh : ContDiffAt ℝ 1 h x)
    (hn : ContDiffAt ℝ 1 n x) (hi : ContDiffAt ℝ 1 i x)
    (hv : ContDiffAt ℝ 1 v x) (hp : ContDiffAt ℝ 1 p x)
    (hr : ContDiffAt ℝ 1 r x) (hr₀ : r x = 0)
    (hh₀ : h x = 0) (hp₀ : p x = 0)
    (hF : ContDiffAt ℝ 3 (Function.uncurry F) (0, n x)) :
    ∃ (A : Fin 2 → Fin 2 → P → C(K, ℝ)) (b : P → C(K, ℝ)),
      (∀ j k, ContDiffAt ℝ 1 (A j k) x) ∧ ContDiffAt ℝ 1 b x ∧
      ∀ᶠ q in 𝓝 x, ∀ y : K,
        (∀ j k, A j k q y = comparisonA F 1 (n q) (i q)
          (h q • y.val) (r q + h q * v q y) (p q y) j k) ∧
        b q y = comparisonB F 1 (n q) (i q)
          (h q • y.val) (r q + h q * v q y) (p q y) := by
  have ht : ContDiffAt ℝ 1 (fun q => ContinuousMap.const K (r q) + h q • v q) x :=
    ((ContinuousLinearMap.const ℝ K : ℝ →L[ℝ] C(K, ℝ)).contDiff.contDiffAt.comp x hr).add
      (hh.smul hv)
  obtain ⟨J, hJ, hval⟩ := comparison_jet hh hn hi ht hp
  let a := fun j k (z : Jet) =>
    comparisonA F 1 z.2.1 z.2.2.1 (z.1 • z.2.2.2.1) z.2.2.2.2.1 z.2.2.2.2.2 j k
  let f := fun z : Jet => mixedNormalTrace F
    ((1 : ℝ) • (z.2.2.1 (z.1 • z.2.2.2.1) + z.2.2.2.2.1 • z.2.1)) (z.2.1 - z.2.2.1 z.2.2.2.2.2)
  have hc (y : K) :
      (∀ j k, ContDiffAt ℝ 1 (a j k) (J x y)) ∧ ContDiffAt ℝ 1 f (J x y) := by
    refine comparison_coefficients (F := F) (x := J x y)
      contDiffAt_const contDiffAt_snd.fst contDiffAt_snd.snd.fst
      (contDiffAt_fst.smul contDiffAt_snd.snd.snd.fst) contDiffAt_snd.snd.snd.snd.fst
      contDiffAt_snd.snd.snd.snd.snd ?_
    simpa [hval, hh₀, hr₀, hp₀] using hF
  choose A hA ha using fun j k =>
    comparison_evaluation_local (f := a j k) (J x) (fun y => (hc y).1 j k)
  obtain ⟨b, hb, hb'⟩ := comparison_evaluation_local (f := f) (J x) (fun y => (hc y).2)
  refine ⟨fun j k => A j k ∘ J, b ∘ J, fun j k => (hA j k).comp x hJ, hb.comp x hJ, ?_⟩
  have ha' := eventually_all.mpr fun j => eventually_all.mpr fun k => ha j k
  filter_upwards [hJ.continuousAt.eventually ha', hJ.continuousAt.eventually hb'] with q hq hq'
  intro y
  constructor
  · intro j k
    simpa only [Function.comp_apply, a, hval, ContinuousMap.add_apply, ContinuousMap.const_apply,
      ContinuousMap.smul_apply, smul_eq_mul] using hq j k y
  · simpa only [Function.comp_apply, f, comparisonB, hval, one_mul, ContinuousMap.add_apply,
      ContinuousMap.const_apply, ContinuousMap.smul_apply, smul_eq_mul] using hq' y

end RemovableSingularityLean.RemovalCriteria
