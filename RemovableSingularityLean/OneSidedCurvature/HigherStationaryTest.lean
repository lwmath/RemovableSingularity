/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeChordBounds
public import RemovableSingularityLean.OneSidedCurvature.HigherFluxChart
public import RemovableSingularityLean.OneSidedCurvature.HigherSurfaceTest
public import RemovableSingularityLean.OneSidedCurvature.HigherDivUnique
import RemovableSingularityLean.OneSidedCurvature.HigherChartTransport
import RemovableSingularityLean.OneSidedCurvature.HigherLiftLp

/-!
# The local logarithmic test on a stationary surface

§4. Use the same graph for all real powers, both vector
fields, and the density. Choose the numerical constants first. Neither
the chart nor the choice of a local normal must be uniform in the center.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric MeasureTheory Set LocalGeometry Filter Topology RemovalCriteria
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ
local notation "U" => ball (0 : E3) 1
local notation "B" => ball (0 : Plane)

theorem higher_stationary_test {l : ℝ} (hl : 0 < l)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
      tubeChordBounds F J₀ →
    ∀ {S : Set E3} {x : E3},
      embedded_surface S → massStationary F S → x ∈ S → x ∈ ball (0 : E3) (1 / 2) →
    ∃ (A : HigherFluxChart F S) (f : E3 → ℝ),
      let μ := surfaceMeasure E3
      let V := higherSurfaceV F S
      A.x = x ∧ MemLp A.L 2 (μ.restrict (S ∩ A.O)) ∧ MemLp A.Y 2 (μ.restrict (S ∩ A.O)) ∧
      IntegrableOn f (S ∩ A.O) μ ∧
      (∀ᵐ z ∂μ.restrict (S ∩ A.O), 1 ≤ V z ∧ c * ‖A.L z‖ ^ 2 - M * V z ^ 2 ≤ ⟪A.Y z,A.L z⟫ ∧
        ‖A.Y z‖ ≤ M * (‖A.L z‖ + V z) ∧ -M * V z ^ 2 ≤ f z) ∧
      ∀ η : ℝ, higherLocalTest S A.O V f A.L A.Y η := by
  obtain ⟨c,M,hc,hM,h⟩ := higher_stationary_flux hl hJ₀
  refine ⟨c,M,hc,hM,?_⟩
  intro F hb hh hf hell hjoint
    S x hs hstat hx hx'
  obtain ⟨X,N,Q,E,r,R,dT,hr,hrR,h₀,hm,hT,hd,hθ,hg,hθd,hbd⟩ := h hb hh hf hell hjoint hs hstat hx hx'
  let A := higherChartShape Q N E
  let H := fun y => mixedNormalTrace F (X y) (N y)
  let P := fun y => frameHessian (F (X y)) (N y) (fun i => E i y)
  let T := fun y => higherTensor (P y) (A y) (H y)
  let V := fun y => higherV (T y)
  let a := fun y => T y 0 0
  let b := fun y => T y 0 1
  let da := fun y k => dT y k 0 0
  let db := fun y k => dT y k 0 1
  let U₁ := fun y => da y - (2*b y) • higherSpin E y
  let U₂ := fun y => db y + (2*a y) • higherSpin E y
  let θ := fun y => higherAngular (a y) (b y) (V y) (U₁ y) (U₂ y)
  let dθ := fun y =>
    higherAngularDensity (a y) (b y) (V y) (U₁ y) (U₂ y) (higherSpinDensity E y)
  let Z := fun y => higherLog (a y) (b y) (V y) (da y) (db y)
  let Δ := fun y => higherFrameDet (fun i => Q (E i y))
  let G := fun y => higherLift Q E y (Z y)
  let W := fun y => higherTurn Q E y (θ y)
  let f := fun y => -(Δ y * dθ y)
  let π := fun z => Q (z - x)
  have hc' (y) (hy : y ∈ B R) := (hm y hy).1
  have hq (y) (hy : y ∈ B R) := (hm y hy).2.2.2.2.2.1
  have he (i) : ContinuousOn (E i) (B R) :=
    fun y hy => ((hm y hy).2.2.2.2.2.2.2.1 i).continuousAt.continuousWithinAt
  obtain ⟨hG,hW,hf'⟩ := higher_lift_lp (da := da) (db := db) (θ := θ) hrR Q (hT 0 0) (hT 0 1)
    (fun k => (hd k 0 0).1) (fun k => (hd k 0 1).1) hθ hg he
  let t := r / 2
  have ht : 0 < t := half_pos hr
  have htr : t < r := half_lt_self hr
  have htR := htr.trans hrR
  have hsub' : B t ⊆ B R := ball_subset_ball htR.le
  let C : HigherFluxChart F S :=
    ⟨x,X,N,Q,E,T,dT,t,R,ht,htR,h₀,fun _ => rfl,by
      intro y hy
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,_,_,h₁₃⟩ := hm y hy
      exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃⟩,hT,hd⟩
  have hid {Y : Type} (L : Plane → Y) : L =ᵐ[volume.restrict (B t)] (L ∘ π) ∘ X := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    simp only [Function.comp_apply, π, hq y (hsub' hy)]
  have hle := Measure.restrict_mono_set volume (show B t ⊆ B r from ball_subset_ball htr.le)
  refine ⟨C,f ∘ π,rfl,?_,?_,?_,?_,?_⟩
  · rw [C.image]
    exact (higher_memLp_two_image_iff htR hc' hq (G ∘ π)).mpr
      ((memLp_congr_ae (hid G)).mp (hG.mono_measure hle))
  · rw [C.image]
    exact (higher_memLp_two_image_iff htR hc' hq (W ∘ π)).mpr
      ((memLp_congr_ae (hid W)).mp (hW.mono_measure hle))
  · rw [C.image]
    exact (higher_integrable_image_iff htR hc' hq _).mpr
      ((hf'.integrable.mono_measure hle).congr (hid f))
  · rw [C.image]
    change ∀ᵐ z ∂(surfaceMeasure E3).restrict (X '' B t), 1 ≤ higherSurfaceV F S z ∧
      c * ‖G (π z)‖ ^ 2 - M * higherSurfaceV F S z ^ 2 ≤ ⟪W (π z),G (π z)⟫ ∧
      ‖W (π z)‖ ≤ M * (‖G (π z)‖ + higherSurfaceV F S z) ∧
      -M * higherSurfaceV F S z ^ 2 ≤ f (π z)
    apply (higher_ae_image_iff (fun y hy => hc' y (hsub' hy)) (fun y hy => hq y (hsub' hy)) _).mpr
    filter_upwards [hbd.filter_mono (ae_mono hle), ae_restrict_mem measurableSet_ball] with y hy hy'
    obtain ⟨_,_,_,_,_,hq',_,_,_,_,_,hv,_⟩ := hm y (hsub' hy')
    simp only [π,hq',← hv]
    exact ⟨one_le_higherV _,hy⟩
  intro η ψ hψ hsup
  have him : tsupport ψ ∩ S ⊆ X '' B t := by
    change tsupport ψ ∩ S ⊆ C.X '' B C.r
    rw [← C.image, inter_comm]
    exact inter_subset_inter (Subset.refl _) hsup
  have hj (y) (hy : y ∈ B R) := (hm y hy).2.2.2.2.2.2.2.2
  apply higher_surface_test (V := higherSurfaceV F S) (L := G ∘ π) (Y := W ∘ π)
    (θ := θ) (da := fun k y => da y k) (db := fun k y => db y k) (E := E)
    η ht htr hrR hs hc' (fun y hy => (hm y hy).2.2.2.2.1.1) hq
    (fun y hy => (hj y hy).1) (fun y hy => (hj y hy).2.2.2.2.2.2)
    (fun y hy => ⟨(hj y hy).2.2.2.2.1,(hj y hy).2.2.2.2.2.1⟩)
    (hT 0 0) (hT 0 1) (fun k => (hd k 0 0).1) (fun k => (hd k 0 1).1)
    (fun k => (hd k 0 0).2) (fun k => (hd k 0 1).2) hθ hg hθd _ hψ him
  intro y hy
  have hv := (hj y (hsub' hy)).2.2.2.1
  simp only [Function.comp_apply, π, hq y (hsub' hy), ← hv]
  exact ⟨rfl,rfl,rfl,rfl⟩

end RemovableSingularityLean.OneSidedCurvature
