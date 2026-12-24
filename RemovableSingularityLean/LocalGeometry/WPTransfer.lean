/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.WPNorm
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Independence of the extension outside the disk

§2. The prescribed lift need only solve the normal
intersection equation over the open disk. Weak tests, the restricted
norms and the classical first derivatives are local to that disk.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

theorem nh_height_congr {r p γ C : ℝ} {h k : E → ℝ} (hr : 0 < r)
    (he : EqOn h k (ball 0 r)) (hb : nhHeightBound h r p γ C) :
    nhHeightBound k r p γ C := by
  let V := ball (0 : E) r
  let μ := volume.restrict V
  let q := ENNReal.ofReal p
  let Y := fun (f : E → ℝ) i x => D f x (e i)
  have he' (x) (hx : x ∈ V) : h =ᶠ[𝓝 x] k :=
    (isOpen_ball.eventually_mem hx).mono fun _ hz => he hz
  have hd (x) (hx : x ∈ V) : D h x = D k x := (he' x hx).fderiv_eq
  have hy (i) (x) (hx : x ∈ V) : Y h i x = Y k i x := by unfold Y; rw [hd x hx]
  have h₀ := he (mem_ball_self hr)
  have ha : h =ᵐ[μ] k := (ae_restrict_mem measurableSet_ball).mono fun _ hx => he hx
  have ha' (i) : Y h i =ᵐ[μ] Y k i :=
    (ae_restrict_mem measurableSet_ball).mono fun x hx => hy i x hx
  obtain ⟨hc,hh,hD,hm,hM,Z,hZ,hw,hl⟩ := hb
  refine ⟨?_,?_,?_,(memLp_congr_ae ha).mp hm,fun i => (memLp_congr_ae (ha' i)).mp (hM i),
    Z,hZ,?_,?_⟩
  · intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := hc x hx
    refine ⟨h₁.congr_of_eventuallyEq (he' x hx).symm,?_⟩
    rw [← h₀,← he hx]
    exact ⟨h₂,h₃⟩
  · rw [← h₀]
    constructor
    · intro x hx
      rw [← he hx]
      exact hh.1 x hx
    · intro x hx y hy'
      rw [← he hx, ← he hy']
      exact hh.2 x hx y hy'
  · rw [← h₀]
    constructor
    · intro x hx
      rw [← hd x hx]
      exact hD.1 x hx
    · intro x hx y hy'
      rw [← hd x hx, ← hd y hy']
      exact hD.2 x hx y hy'
  · intro φ hφ hs ht i j
    obtain ⟨h₁,h₂⟩ := hw φ hφ hs ht i j
    have H (f : E → ℝ) (i) : (∫ x in V, f x * D k x (e i)) = ∫ x in V, f x * D h x (e i) :=
      setIntegral_congr_fun measurableSet_ball fun x hx => by rw [hd x hx]
    have K : (∫ x in V, D φ x (e i) * k x) = ∫ x in V, D φ x (e i) * h x :=
      setIntegral_congr_fun measurableSet_ball fun x hx => by rw [he hx]
    exact ⟨(H φ i).trans (h₁.trans (congrArg Neg.neg K.symm)),
      h₂.trans (congrArg Neg.neg (H (fun x => D φ x (e j)) i).symm)⟩
  · have hlp : lpNorm k q μ = lpNorm h q μ :=
      congrArg ENNReal.toReal (eLpNorm_congr_ae ha.symm)
    have hylp (i) : lpNorm (Y k i) q μ = lpNorm (Y h i) q μ :=
      congrArg ENNReal.toReal (eLpNorm_congr_ae (ha' i).symm)
    have hV : (fun x : V => k x) = fun x : V => h x := funext fun x => (he x.2).symm
    have hdV : (fun x : V => D k x) = fun x : V => D h x := funext fun x => (hd x x.2).symm
    have heq (x : V) : k x = h x := congrFun hV x
    have hdq (x : V) : D k x = D h x := congrFun hdV x
    change lpNorm k q μ + (∑ i, lpNorm (Y k i) q μ) + (∑ i, ∑ j, lpNorm (Z i j) q μ) +
      (⨆ x : V, |k x|) + (⨆ x : V, ‖D k x‖) +
      (⨆ x : V, ⨆ y : V, ‖D k x - D k y‖ / dist (x : E) y ^ γ) ≤ C * k 0
    simp only [hlp,hylp,heq,hdq,← h₀]
    exact hl

end RemovableSingularityLean.LocalGeometry
