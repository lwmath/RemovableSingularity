/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffPaired
public import RemovableSingularityLean.OneSidedCurvature.TubeAffAlign
import RemovableSingularityLean.OneSidedCurvature.TubeAffReverse
import RemovableSingularityLean.OneSidedCurvature.TubeHeightJet
import RemovableSingularityLean.LocalGeometry.JOTranslateFrame
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Affine estimates with the intrinsic tilt and curvature difference

§4. Use the sign realizing the measured shape
difference only at the comparison point. Neither the equation nor
its weak derivatives require differentiating that sign.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Shape" => E3 →L[ℝ] E3
local notation "Args" => (E3 × ℝ) × (E3 × Shape)
local notation "Data" => Args × (E3 × E3)
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "B" => ball (0 : E3) 1
variable {F : E3 → E3 → ℝ}

open Filter Topology
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem tube_aff_local_shape {X N : Plane → E3} {x : Plane} {A : Shape} {d : E3 → ℝ}
    (hc : ContDiffAt ℝ 2 X x) (hi : Function.Injective (D X x)) (hn : ‖N x‖ = 1)
    (ht : ∀ i, ⟪N x,D X x (b i)⟫ = 0)
    (hN : N =ᶠ[𝓝 x] leafNormal d ∘ X)
    (hA : ∀ i, A (D X x (b i)) = D N x (b i)) (hzero : A (N x) = 0)
    (hd : DifferentiableAt ℝ (leafNormal d) (X x)) :
    A = (D (leafNormal d) (X x)).comp (svProj (N x)) := by
  let T := (D (leafNormal d) (X x)).comp (svProj (N x))
  have hT (i) : A (D X x (b i)) = T (D X x (b i)) := by
    rw [hA,hN.fderiv_eq,fderiv_comp x hd (hc.differentiableAt (by decide))]
    change _ = D (leafNormal d) (X x) (D X x (b i) - ⟪N x,D X x (b i)⟫ • N x)
    rw [ht,zero_smul,sub_zero]
    rfl
  have hz : T (N x) = 0 := by
    change D (leafNormal d) (X x) (N x - ⟪N x,N x⟫ • N x) = 0
    rw [real_inner_self_eq_norm_sq,hn,one_pow,one_smul,sub_self,map_zero]
  obtain ⟨_,hy,hdual⟩ := jo_dual hc hi ht
  change A = T
  apply ContinuousLinearMap.ext
  intro v
  have hex := jo_dual_expand hn ht hy hdual v
  rw [← sub_add_cancel v (⟪N x,v⟫ • N x),← hex]
  simp only [map_add,map_sum,map_smul,hT,hzero,hz]

theorem tube_aff_estimate {M : ℝ} (hM : 0 ≤ M) {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
    (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
    (∀ x ∈ B, ∀ n, n ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,n)) →
    tubeChordBounds F J₀ → ∀ {S U : Set E3} {d : E3 → ℝ} {e t : E3} {w : E3 → ℝ}
      {X N m X₀ N₀ : Plane → E3} {A A₀ : Plane → Shape}
      {f f₀ : Plane → Fin 2 → E3} {x y : Plane},
      let h := graphHeight e w
      let W := tubeChartZ F X₀ N₀ N₀ t y
      let g := tubeChartG F X₀ N₀ N₀ A₀ f₀ t y
      let lam := ‖gradient h (X₀ y)‖
      let Y := lam • svProj (N₀ y) ((toDual ℝ E3).symm W)
      U ⊆ K → ‖e‖ = 1 → ‖t‖ = 1 →
      (∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e)) →
      (∀ z ∈ U, ‖D w (z - ⟪e,z⟫ • e)‖ ≤ 1) →
      (∀ z ∈ U, ‖D (D w) (z - ⟪e,z⟫ • e)‖ ≤ M) →
      X x ∈ U → X₀ y ∈ U → X₀ y = X x + (-h (X x)) • e →
      ContDiffAt ℝ 2 X₀ y → Function.Injective (D X₀ y) → ‖N₀ y‖ = 1 →
      (∀ i, ⟪N₀ y,D X₀ y (b i)⟫ = 0) → N₀ =ᶠ[𝓝 y] leafNormal h ∘ X₀ →
      (∀ i, A₀ y (D X₀ y (b i)) = D N₀ y (b i)) → A₀ y (N₀ y) = 0 →
      Orthonormal ℝ (f₀ y) → (∀ i, ⟪N₀ y,f₀ y i⟫ = 0) →
      ContDiffAt ℝ 2 X x → Function.Injective (D X x) → ‖N x‖ = 1 →
      (∀ i, ⟪N x,D X x (b i)⟫ = 0) → m =ᶠ[𝓝 x] leafNormal h ∘ X →
      A x (N x) = 0 → Orthonormal ℝ (f x) → (∀ i, ⟪N x,f x i⟫ = 0) →
      embedded_surface S → X x ∈ S → defines_surface_at 2 d S (X x) →
      N =ᶠ[𝓝 x] leafNormal d ∘ X → (∀ i, A x (D X x (b i)) = D N x (b i)) →
      let tilt := tubeTilt S e w (X x)
      let defect := tubeDefect S (leafNormal h) (tubeReference e w) (X x)
      ‖tubeChartZ F X N m t x - toDual ℝ E3 (tubeLiftFlux (N x) e Y)‖ ≤
        C * (tilt + |h (X x)|) ∧
      |tubeChartG F X N m A f t x - ⟪N x,e⟫ * (lam * g)| ≤
        C * (defect + tilt + |h (X x)|) := by
  obtain ⟨L,hL,hfamily⟩ := tube_aff_paired hM hJ₀
  refine ⟨2 * L,by positivity,?_⟩
  intro F hh hf hjet
    S U d e t w X N m X₀ N₀ A A₀ f f₀ x y h W g lam Y hu he ht hw hl hm hx hy hxy
    hc₀ hi₀ hn₀ ht₀ hN₀ hA₀ hz₀ hf₀ htan₀ hc hi hn htan hN hz hfr htf hs hxS hd hloc hA
    tilt defect
  have hdx := tube_height_jet he hw hl hm hx
  have hNy : N₀ y = leafNormal h (X x) := by
    have H : N₀ y = leafNormal h (X₀ y) := hN₀.self_of_nhds
    rw [H,hxy]
    exact congrArg NormedSpace.normalize (hdx.2.2.2 _).1
  have hd' : DifferentiableAt ℝ (leafNormal d) (X x) :=
    (gap_local_normal_eventually hd).self_of_nhds.1.differentiableAt one_ne_zero
  have hAx := tube_aff_local_shape hc hi hn htan hloc hA hz hd'
  have hn' : N x = leafNormal d (X x) := hloc.self_of_nhds
  have hal := tube_aff_align hs hxS hd he (hdx.1.differentiableAt (by decide))
  dsimp only at hal
  rw [← hn',← hAx,← hNy] at hal
  have H (N' : Plane → E3) (A' : Plane → Shape)
      (hu' : ‖N' x‖ = 1) (ht' : ∀ i, ⟪N' x,D X x (b i)⟫ = 0)
      (hz' : A' x (N' x) = 0) (hf' : ∀ i, ⟪N' x,f x i⟫ = 0)
      (hal' : 0 ≤ ⟪N' x,N₀ y⟫ ∧ ‖N' x-N₀ y‖ ≤ 2 * tilt ∧
        ‖A' x-tubeReference e w (X x)‖ ≤ defect) :
      ‖tubeChartZ F X N' m t x - toDual ℝ E3 (tubeLiftFlux (N' x) e Y)‖ ≤
        2 * L * (tilt + |h (X x)|) ∧
      |tubeChartG F X N' m A' f t x - ⟪N' x,e⟫ * (lam * g)| ≤
        2 * L * (defect + tilt + |h (X x)|) := by
    have hr := hfamily hh hf hjet hu he ht hw hl hm hx hy hxy hc₀ hi₀ hn₀ ht₀ hN₀ hA₀ hz₀ hf₀ htan₀
      hc hi hu' ht' hN hz' hfr hf' hal'.1
    have h₁ := mul_le_mul_of_nonneg_left hal'.2.1 hL.le
    have h₂ := mul_le_mul_of_nonneg_left hal'.2.2 hL.le
    have h₃ := mul_nonneg hL.le (abs_nonneg (h (X x)))
    have h₄ := mul_nonneg hL.le ((norm_nonneg _).trans hal'.2.2)
    exact ⟨hr.1.trans (by linarith only [h₁,h₃]),hr.2.trans (by linarith only [h₁,h₂,h₃,h₄])⟩
  rcases hal with hpos|hneg
  · exact H N A hn htan hz htf hpos
  have hxB : X x ∈ B := closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) (hu hx)
  have heven : ∀ᶠ y in 𝓝 (X x), ∀ z : E3, F y (-z) = F y z := by
    filter_upwards [isOpen_ball.mem_nhds hxB] with q hq z
    simpa using hh q hq z (-1)
  have hrev := tube_aff_reverse_norm (N' := N) (A' := A) (N := -N) (A := -A)
    heven (Or.inr (by simp)) m f t e Y (lam * g)
  rw [hrev.1,hrev.2]
  exact H (-N) (-A) (by simp [hn]) (fun i => by simp only [Pi.neg_apply,inner_neg_left,htan,neg_zero])
    (by simp [hz]) (fun i => by simp [htf]) hneg

end RemovableSingularityLean.OneSidedCurvature
