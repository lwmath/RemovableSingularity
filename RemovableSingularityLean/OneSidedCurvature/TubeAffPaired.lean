/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffSums
public import RemovableSingularityLean.OneSidedCurvature.TubeAffChart
import RemovableSingularityLean.OneSidedCurvature.TubeHeightJet
import Mathlib.Tactic.NormNum

/-!
# Affine errors on vertically paired charts

§4. Identify the shape and area factor of the reference
chart. The ambient projected coefficients and their gradients agree
on the two charts at the vertical foot. The bound is uniform over
the target immersion and all choices of tangent frames.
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

theorem tube_aff_paired {M : ℝ} (hM : 0 ≤ M) {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
    (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
    (∀ x ∈ B, ∀ n, n ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,n)) →
    tubeChordBounds F J₀ → ∀ {U : Set E3} {e t : E3} {w : E3 → ℝ}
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
      0 ≤ ⟪N x,N₀ y⟫ →
      ‖tubeChartZ F X N m t x - toDual ℝ E3 (tubeLiftFlux (N x) e Y)‖ ≤
        C * (|h (X x)| + ‖N x-N₀ y‖) ∧
      |tubeChartG F X N m A f t x - ⟪N x,e⟫ * (lam * g)| ≤
        C * (‖A x-tubeReference e w (X x)‖ + (|h (X x)| + ‖N x-N₀ y‖)) := by
  obtain ⟨C,hC,hfamily⟩ := tube_aff_sums hM hJ₀
  refine ⟨C,hC,?_⟩
  intro F hh hf hjet
    U e t w X N m X₀ N₀ A A₀ f f₀ x y h W g lam Y hu he ht hw hl hm hx hy hxy
    hc₀ hi₀ hn₀ ht₀ hN₀ hA₀ hz₀ hf₀ htan₀ hc hi hn htan hN hz hfr htf ha
  have hd := (tube_height_jet he hw hl hm hy).1
  have ha₀ := tube_aff_shape hc₀ hi₀ hn₀ ht₀ hN₀ hA₀ hz₀ hd he
  have hT : A₀ y = tubeReference e w (X x) :=
    ha₀.trans (by rw [hxy,tubeReference_translate he])
  have heq : N₀ y = leafNormal h (X₀ y) := hN₀.self_of_nhds
  have hax : lam * ⟪N₀ y,e⟫ = 1 := by
    have H := hd.differentiableAt (by decide)
    rw [heq,← real_inner_smul_left]
    have hG : gradient h (X₀ y) = lam • leafNormal h (X₀ y) :=
      (graph_height_reference_normal he H).2.2.2.2
    rw [← hG,inner_gradient_left]
    exact leaf_axial_derivative (graphHeight_translate he w) H
  have hlam : |lam| ≤ 2 := by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (tube_height_jet he hw hl hm hy).2.1.2
  have hyB : X₀ y ∈ B := closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) (hu hy)
  have hW : W (N₀ y) = 0 := tube_chart_radial
    (hf _ hyB _ (norm_ne_zero_iff.mp (hn₀.trans_ne one_ne_zero))) (hh _ hyB) hn₀ N₀ t
  let c := fun j z => ⟪b₃ j,svProj (leafNormal h z) t⟫
  have h₁ (j) := tube_aff_coeff he hw hl hm hx ((b₃).orthonormal.1 j) ht
  have h₂ (j) := tube_aff_coeff he hw hl hm hy ((b₃).orthonormal.1 j) ht
  have hp := tube_aff_chart F t hc hi hn htan hfr htf hz hN
    (fun j => (h₁ j).1.differentiableAt one_ne_zero)
  have hq : (W,g) = ∑ j, tubeAffModel F (b₃ j) (c j (X x)) (gradient (c j) (X x))
      (A₀ y) (X₀ y,N₀ y) := by
    refine (tube_aff_chart F t hc₀ hi₀ hn₀ ht₀ hf₀ htan₀ hz₀ hN₀
      (fun j => (h₂ j).1.differentiableAt one_ne_zero)).trans ?_
    apply Finset.sum_congr rfl
    intro j _
    have H : c j (X₀ y) = c j (X x) ∧ gradient (c j) (X₀ y) = gradient (c j) (X x) := by
      rw [hxy]
      exact (h₁ j).2.2.2 _
    change tubeAffModel F _ (c j (X₀ y)) (gradient (c j) (X₀ y)) _ _ = _
    rw [H.1,H.2]
  have hs := hfamily hf hjet (c := fun j => c j (X x)) (v := fun j => gradient (c j) (X x))
    (fun j => (h₁ j).2.1) (fun j => (h₁ j).2.2.1)
    ((congrArg norm ha₀).trans_le (tube_reference_norm he hw hl hm hy))
    (hu hx) (hu hy) hn hn₀ ha hp hq hW he hax hlam
  have hdist : ‖X x-X₀ y‖ = |h (X x)| := by
    rw [norm_sub_rev,hxy,add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_eq_abs,abs_neg]
  rw [hdist,hT] at hs
  exact hs

end RemovableSingularityLean.OneSidedCurvature
