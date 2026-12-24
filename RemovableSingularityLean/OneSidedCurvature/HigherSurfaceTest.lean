/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherWeightedAngular
public import RemovableSingularityLean.OneSidedCurvature.HigherTurnTest
public import RemovableSingularityLean.OneSidedCurvature.HigherChartTest
public import RemovableSingularityLean.OneSidedCurvature.HigherTestDensity
public import RemovableSingularityLean.OneSidedCurvature.HigherChartArea

/-!
# The angular equation on one stationary surface chart

§4. An ambient test can be supported in the chart
relative to the surface. Its tangential gradient is used throughout.
The power and the first-order term use the same planar representatives.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric MeasureTheory Set LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Vec" => Fin 2 → ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "B" => ball (0 : Plane)
local notation "μ" => fun t : ℝ => volume.restrict (B t)

theorem higher_surface_test {S : Set E3} {x : E3} {X : Plane → E3} {Q : E3 →L[ℝ] Plane}
    {E : Fin 2 → Plane → E3} {V f : E3 → ℝ} {L Y : E3 → E3}
    {a b : Plane → ℝ} {da db : Fin 2 → Plane → ℝ} {θ : Plane → Vec} {g : Plane → ℝ}
    {r s R : ℝ} (η : ℝ) (hr : 0 < r) (hrs : r < s) (hsR : s < R)
    (hs : embedded_surface S)
    (hc : ∀ y ∈ B R, ContDiffAt ℝ 2 X y) (hm : ∀ y ∈ B R, X y ∈ S)
    (hq : ∀ y ∈ B R, Q (X y - x) = y)
    (he : ∀ y ∈ B R, Orthonormal ℝ (fun i => E i y))
    (hback : ∀ y ∈ B R, ∀ i, D X y (Q (E i y)) = E i y)
    (hj : ∀ y ∈ B R, let Δ := higherFrameDet (fun i => Q (E i y))
      0 < Δ ∧ Δ * joArea X y = 1)
    (ha : ContinuousOn a (B R)) (hb : ContinuousOn b (B R))
    (hda : ∀ i, MemLp (da i) 4 (μ R)) (hdb : ∀ i, MemLp (db i) 4 (μ R))
    (hwa : ∀ i, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B R →
      (∫ x in B R, da i x * ψ x) = -(∫ x in B R, a x * D ψ x (e i)))
    (hwb : ∀ i, ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B R →
      (∫ x in B R, db i x * ψ x) = -(∫ x in B R, b x * D ψ x (e i)))
    (hθ : ∀ i, MemLp (fun x => θ x i) 4 (μ s)) (hg : IntegrableOn g (B s))
    (hd : ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B s →
      (∫ x in B s, φ x * g x) =
        -(∫ x in B s, D φ x (e 0) * θ x 1 - D φ x (e 1) * θ x 0))
    (hrep : ∀ y ∈ B r,
      let Z := higherLog (a y) (b y) (V (X y)) (fun k => da k y) (fun k => db k y)
      V (X y) = Real.sqrt (1 + a y ^ 2 + b y ^ 2) ∧
      f (X y) = -(higherFrameDet (fun i => Q (E i y)) * g y) ∧
      L (X y) = higherLift Q E y Z ∧ Y (X y) = higherTurn Q E y (θ y))
    {ψ : E3 → ℝ} (hψ : ContDiff ℝ 1 ψ) (hu : tsupport ψ ∩ S ⊆ X '' B r) :
    IntegrableOn (higherTestDensity S V f L Y η ψ) S (surfaceMeasure E3) ∧
      (∫ z in S, higherTestDensity S V f L Y η ψ z ∂surfaceMeasure E3) = 0 := by
  have hrR := hrs.trans hsR
  obtain ⟨φ,hφ,hk,ht,hD⟩ := higher_chart_test hrR hs hc hm hq hback hψ hu
  let Δ := fun y => higherFrameDet (fun i => Q (E i y))
  let d := higherTestDensity S V f L Y η ψ
  let W := fun y => Real.sqrt (1 + a y ^ 2 + b y ^ 2)
  let Z := fun y => higherLog (a y) (b y) (W y) (fun k => da k y) (fun k => db k y)
  let H := fun y => W y ^ η * (φ y * g y + η * φ y * higherWedge (Z y) (θ y) +
    higherWedge (fun k => D φ y (e k)) (θ y))
  have hsub : B r ⊆ B R := ball_subset_ball hrR.le
  have hzero (z) (hz : z ∈ S) (hz' : z ∉ X '' B r) : d z = 0 :=
    higher_test_vanish (fun h => hz' (hu ⟨h,hz⟩))
  obtain ⟨hi,_,hi'⟩ := higher_area_supported (J := Δ) hs
    (fun y hy => hm y (hsub hy)) (fun y hy => hc y (hsub hy)) (fun y hy => hq y (hsub hy))
    (fun y hy => (hj y (hsub hy)).2) d hzero
  have heq : EqOn (fun y => d (X y) / Δ y) (fun y => -H y) (B r) := by
    intro y hy
    have hy' := hsub hy
    obtain ⟨hval,hgrad⟩ := hD y hy'
    have hval' : φ y = ψ (X y) := hval.self_of_nhds
    obtain ⟨hv,hf,hl,hyf⟩ := hrep y hy
    dsimp only [d,higherTestDensity,H,Z,W]
    rw [hf,hl,hyf,hv,← hval']
    exact higher_turn_test (hj y hy').1 rfl (he y hy') _ _ _ _ _ _ _ _ hgrad
  have hH : IntegrableOn H (B r) ∧ (∫ y in B r, H y) = 0 :=
    higher_weighted_angular (θ := θ) η hr hrs hsR ha hb hda hdb hwa hwb hθ hg hd hφ hk ht
  refine ⟨hi.mpr ((integrableOn_congr_fun heq measurableSet_ball).mpr hH.1.neg), ?_⟩
  change (∫ z in S, d z ∂surfaceMeasure E3) = 0
  rw [hi', setIntegral_congr_fun measurableSet_ball heq, integral_neg, hH.2, neg_zero, mul_zero]

end RemovableSingularityLean.OneSidedCurvature
