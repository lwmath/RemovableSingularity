/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.SlideDisksSecond
public import RemovableSingularityLean.LocalGeometry.JOBase
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-!
# The second variation along a prescribed area polynomial

§2. Evaluate the jet Hessian as a scalar second derivative
and compare it with the same energy along the area-vector curve.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ

private theorem sv_quadratic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} {x : V} (hc : ContDiffAt ℝ 2 f x) (v a : V) :
    deriv (deriv (fun t : ℝ => f (x + t • v + (t ^ 2 / 2) • a))) 0 =
      D (D f) x v v + D f x a := by
  let c (t : ℝ) := x + t • v + (t ^ 2 / 2) • a
  let d (t : ℝ) := v + t • a
  have hc₀ : c 0 = x := by simp [c]
  have hd₀ : d 0 = v := by simp [d]
  have hd (t : ℝ) : HasDerivAt c (d t) t := by
    have hu : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1
      norm_num
    simpa only [one_smul, d] using!
      (((hasDerivAt_id' t).smul_const v).const_add x).add (hu.smul_const a)
  have he : deriv (f ∘ c) =ᶠ[𝓝 0] fun t => D f (c t) (d t) := by
    have hcont : Tendsto c (𝓝 0) (𝓝 x) := hc₀ ▸ (hd 0).continuousAt
    filter_upwards [hcont.eventually (hc.eventually (by simp))] with t ht
    exact ((ht.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (hd t)).deriv
  have h₁ := ((hc.fderiv_right (m := 1) (by decide)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hd 0) hc₀.symm
  have h₂ : HasDerivAt d a 0 := by
    simpa only [one_smul, d] using (((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add v)
  exact he.deriv_eq.trans (by
    simpa only [Function.comp_apply, hc₀, hd₀] using (h₁.clm_apply h₂).deriv)

local notation "I₃" => ContinuousLinearMap.id ℝ E3

theorem sv_cofactor_chain {F : E3 → E3 → ℝ} {Y : E3 → E3} {x n b a : E3}
    (hc : ContDiffAt ℝ 2 (Function.uncurry F) (x, n))
    (h : ∀ᶠ t : ℝ in 𝓝 0, cofactorNormal (I₃ + t • D Y x) n =
      n + t • b + (t ^ 2 / 2) • a) :
    let f := Function.uncurry F
    secondVariationDensity F Y x n =
      D (D f) (x, n) (Y x, b) (Y x, b) + D f (x, n) (0, a) := by
  intro f
  let z := (x, I₃, n)
  have hc' : ContDiffAt ℝ 2 (cofactorJetEnergy F) z := by
    apply contDiffAt_cofactorJetEnergy
    simp only [z, cofactorNormal_id]
    exact hc
  have he : (fun t : ℝ => cofactorJetEnergy F
      (z + t • fieldJet Y x + (t ^ 2 / 2) • 0)) =ᶠ[𝓝 0]
      fun t => f ((x, n) + t • (Y x, b) + (t ^ 2 / 2) • (0, a)) := by
    filter_upwards [h] with t ht
    have hz : (t ^ 2 / 2) • (0 : E3 × (E3 →L[ℝ] E3) × E3) = 0 := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (t ^ 2 / 2) • (0 : E3) = 0
        rw [smul_zero]
      · change (t ^ 2 / 2) • (0 : E3 →L[ℝ] E3) = 0
        ext1 v
        rw [smul_apply, zero_apply, smul_zero]
      · change (t ^ 2 / 2) • (0 : E3) = 0
        rw [smul_zero]
    rw [hz, add_zero]
    simp only [cofactorJetEnergy, z, fieldJet, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_zero, add_zero, ht, f, Function.uncurry]
  have hk := ((sv_quadratic hc' (fieldJet Y x) 0).symm.trans he.deriv.deriv_eq).trans
    (sv_quadratic hc (Y x, b) (0, a))
  simpa only [map_zero, add_zero, secondVariationDensity, z, f] using hk

end RemovableSingularityLean.LocalGeometry
