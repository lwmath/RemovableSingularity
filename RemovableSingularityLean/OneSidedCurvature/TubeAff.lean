/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffData
public import RemovableSingularityLean.OneSidedCurvature.TubeAffFields
public import RemovableSingularityLean.OneSidedCurvature.TubeAffEstimate
public import RemovableSingularityLean.OneSidedCurvature.TubeAffFoot
import RemovableSingularityLean.OneSidedCurvature.TubeHeightJet
import RemovableSingularityLean.OneSidedCurvature.TubeReferenceDiv
import RemovableSingularityLean.LocalGeometry.JOTangent
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose

/-!
# Weak affine equation for a stationary pair

§4. For compatible charts of two stationary surfaces,
derive the scalar Jacobi equation of each projected normal component
and both pointwise error estimates. The corrected pair is independent
of the test. The potential uses the same tangent frame as stability.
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
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
open MeasureTheory

theorem tube_aff {M l : ℝ} (hl : 0 < l) (hM : 0 ≤ M) {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
    (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
    (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
    (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
    tubeChordBounds F J₀ → ∀ {S U : Set E3} {p e t : E3} {d w : E3 → ℝ}
      {r s R : ℝ} {a : Fin 2 → E3} {P : Plane → Plane}
      {X₀ X : Plane → E3} {f : Plane → Fin 2 → E3},
      let h := graphHeight e w
      let N := leafNormal d ∘ X
      let A := fun y => (D (leafNormal d) (X y)).comp (svProj (N y))
      let v := fun y => ⟪t,svProj (leafNormal h (X y)) (N y)⟫
      IsOpen U → U ⊆ K → ‖e‖ = 1 → ‖t‖ = 1 →
      (∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e)) →
      (∀ z ∈ U, ‖D w (z - ⟪e,z⟫ • e)‖ ≤ 1) →
      (∀ z ∈ U, ‖D (D w) (z - ⟪e,z⟫ • e)‖ ≤ M) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → stationary F S U →
      0 < s → s < R → tubeCross (a 0) (a 1) = e →
      (∀ y ∈ Cl R, ContDiffAt ℝ 2 X₀ y) → (∀ y ∈ Cl R, Function.Injective (D X₀ y)) →
      MapsTo X₀ (Cl R) U → (∀ y ∈ Cl R, ∀ᶠ z in 𝓝 y, h (X₀ z) = 0) →
      (∀ y ∈ Disk R, ∀ i, ⟪a i,X₀ y-p⟫ = y i) →
      (∀ x ∈ Cl r, ContDiffAt ℝ 2 P x) → MapsTo P (Cl r) (Cl s) →
      (∀ x ∈ Cl r, ContDiffAt ℝ 2 X x) → (∀ x ∈ Cl r, Function.Injective (D X x)) →
      MapsTo X (Cl r) U → (∀ x ∈ Cl r, ∀ᶠ z in 𝓝 x, X z ∈ S) →
      (∀ x ∈ Cl r, defines_surface_at 2 d S (X x)) →
      (∀ x ∈ Disk r, ∀ i, ⟪a i,X x-p⟫ = P x i) →
      (∀ x ∈ Disk r, Orthonormal ℝ (f x) ∧ ∀ i, ⟪N x,f x i⟫ = 0) →
      let fields := fun x => tubeAffFields F e t w (X x) (N x) (A x)
      let Z := fun x => (fields x).1
      let G := fun x => (fields x).2
      (∀ x ∈ Disk r, ‖Z x‖ ≤ C * (tubeTilt S e w (X x) + |h (X x)|) ∧
        |G x| ≤ C * (tubeDefect S (leafNormal h) (tubeReference e w) (X x) +
          tubeTilt S e w (X x) + |h (X x)|)) ∧
      ∀ u : Plane → ℝ, ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ Disk r →
        let H := fun x => joArea X x * (joP F (X x,N x) (svGrad X v x) (svGrad X u x) -
          joQ F (X x,N x) (f x) (fun i => A x (f x i)) * v x * u x -
          Z x (svGrad X u x) + G x * u x)
        IntegrableOn H (Disk r) ∧ (∫ x in Disk r, H x) = 0 := by
  obtain ⟨C,hC,hfamily⟩ := tube_aff_estimate hM hJ₀
  refine ⟨C,hC,?_⟩
  intro F hb hh hf hjet
    S U p e t d w r s R a P X₀ X f h N A v ho hu he ht hw hd hm href hs hstat
    hpos hsR ha hc₀ hi₀ hU₀ hz₀ hcoord₀ hP hmap hc hi hU hx hdef hcoord hfr fields Z G
  let N₀ := leafNormal h ∘ X₀
  let A₀ := fun y => (D (leafNormal h) (X₀ y)).comp (svProj (N₀ y))
  have hB : U ⊆ B := hu.trans (closedBall_subset_ball (by norm_num))
  have hf' (y) (hy : y ∈ B) z (hz : z ≠ 0) : ContDiffAt ℝ 2 (Function.uncurry F) (y,z) :=
    (hf y hy z hz).of_le (by decide)
  have hg₀ (y) (hy : y ∈ Cl R) : ContDiffAt ℝ 2 h (X₀ y) ∧ gradient h (X₀ y) ≠ 0 := by
    obtain ⟨h₁,h₂,_⟩ := tube_height_jet he hw hd hm (hU₀ hy)
    exact ⟨h₁,norm_pos_iff.mp (zero_lt_one.trans_le h₂.1)⟩
  have hzero (y) (hy : y ∈ Disk R) := (hz₀ y (ball_subset_closedBall hy)).self_of_nhds
  have hdiv₀ (y) (hy : y ∈ Disk R) := (tube_reference_zero hl hb hh hf' ho he hw hd href
    (hU₀ (ball_subset_closedBall hy)) (hB (hU₀ (ball_subset_closedBall hy))) (hzero y hy)).1
  have hframe (y) (hy : y ∈ Disk R) := jo_patch_frame
    (n := N₀ y) (NormedSpace.norm_normalize (hg₀ y (ball_subset_closedBall hy)).2)
  choose! f₀ hfo hft using hframe
  obtain ⟨hN₀,hn₀,ht₀,hF₀,hh₀,hshape₀,hA₀⟩ := tube_aff_data hh hf
    (fun _ hy => hB (hU₀ hy)) hc₀ hg₀ hz₀ hdiv₀ (f := f₀) (fun y hy => ⟨hfo y hy,hft y hy⟩)
  have hg (x) (hx' : x ∈ Cl r) : ContDiffAt ℝ 2 d (X x) ∧ gradient d (X x) ≠ 0 := by
    have H := hdef x hx'
    refine ⟨contMDiffAt_iff_contDiffAt.mp H.1,fun hz => ?_⟩
    have hn : ‖leafNormal d (X x)‖ = 1 := (gap_local_normal_eventually H).self_of_nhds.2.1
    simp [leafNormal,hz] at hn
  have hz (x) (hx' : x ∈ Cl r) : ∀ᶠ z in 𝓝 x, d (X z) = 0 := by
    filter_upwards [hx x hx',(hc x hx').continuousAt.eventually (hdef x hx').2.2]
      with z hzs heq
    exact heq.mp hzs
  have hdiv (x) (hx' : x ∈ Disk r) := tube_patch_div hl hb hh hf' hs ho hstat
    (hx x (ball_subset_closedBall hx')).self_of_nhds (hU (ball_subset_closedBall hx'))
    (hB (hU (ball_subset_closedBall hx'))) (hdef x (ball_subset_closedBall hx'))
  obtain ⟨hN,hn,htan,hF,hh',hshape,_⟩ := tube_aff_data hh hf
    (fun _ hy => hB (hU hy)) hc hg hz hdiv hfr
  let W := tubeChartZ F X₀ N₀ N₀ t
  let g := tubeChartG F X₀ N₀ N₀ A₀ f₀ t
  let lam := fun y => ‖gradient h (X₀ y)‖
  let Y := fun y => lam y • svProj (N₀ y) ((toDual ℝ E3).symm (W y))
  let m := N₀ ∘ P
  let V := fun y => ⟪t,svProj (m y) (N y)⟫
  let Z' := fun x => tubeChartZ F X N m t x - toDual ℝ E3 (tubeLiftFlux (N x) e (Y (P x)))
  let G' := fun x => tubeChartG F X N m A f t x - ⟪N x,e⟫ * (lam (P x) * g (P x))
  have hmem (x) (h' : x ∈ Disk r) := closedBall_subset_ball hsR (hmap (ball_subset_closedBall h'))
  have hfoot (x) (h' : x ∈ Disk r) :=
    tube_aff_foot he ha (fun i => (hcoord x h' i).trans (hcoord₀ _ (hmem x h') i).symm)
      (hzero _ (hmem x h'))
  have hm' (x) (h' : x ∈ Disk r) : m =ᶠ[𝓝 x] leafNormal h ∘ X :=
    (isOpen_ball.eventually_mem h').mono fun z hz' => (hfoot z hz').2.1
  have hid (x) (h' : x ∈ Disk r) : fields x = (Z' x,G' x) := by
    have h₁ := ball_subset_closedBall h'
    have h₂ := ball_subset_closedBall (hmem x h')
    obtain ⟨_,_,hzx,hfx,hftx,_⟩ := hshape x h'
    obtain ⟨_,_,hzy,hfy,hfty,_⟩ := hshape₀ _ (hmem x h')
    exact tube_aff_fields_chart (f₀ := f₀) (A := A) (N := N) (f := f) (X₀ := X₀)
      F he ht hw hd hm (hU h₁) (hU₀ h₂) (hfoot x h').1 (hc x h₁) (hi x h₁) (hn x h₁)
      (fun i => htan x h₁ (b i)) hfx hftx hzx (hm' x h')
      (hc₀ _ h₂) (hi₀ _ h₂) (hn₀ _ h₂) (fun i => ht₀ _ h₂ (b i)) hfy hfty hzy
  constructor
  · intro x h'
    have h₁ := ball_subset_closedBall h'
    have h₂ := ball_subset_closedBall (hmem x h')
    obtain ⟨hax,_,hzx,hfx,hftx,_⟩ := hshape x h'
    obtain ⟨hay,_,hzy,hfy,hfty,_⟩ := hshape₀ _ (hmem x h')
    unfold Z G
    rw [hid x h']
    exact hfamily hh hf hjet hu he ht hw hd hm (hU h₁) (hU₀ h₂) (hfoot x h').1
      (hc₀ _ h₂) (hi₀ _ h₂) (hn₀ _ h₂) (fun i => ht₀ _ h₂ (b i)) .rfl hay hzy hfy hfty
      (hc x h₁) (hi x h₁) (hn x h₁) (fun i => htan x h₁ (b i)) (hm' x h') hzx hfx hftx
      hs (hx x h₁).self_of_nhds (hdef x h₁) .rfl hax
  intro u hu' hk htu H
  let H' := fun x => joArea X x * (joP F (X x,N x) (svGrad X V x) (svGrad X u x) -
    joQ F (X x,N x) (f x) (fun i => A x (f x i)) * V x * u x -
    Z' x (svGrad X u x) + G' x * u x)
  have heq : EqOn H H' (Disk r) := by
    intro x h'
    have hv : v =ᶠ[𝓝 x] V := (hm' x h').symm.mono fun z hz' =>
      congrArg (fun n => ⟪t,svProj n (N z)⟫) hz'
    have hgrad : svGrad X v x = svGrad X V x := by simp only [svGrad,hv.fderiv_eq]
    unfold H H' Z G
    rw [hv.self_of_nhds,hgrad,hid x h']
  rw [integrableOn_congr_fun heq measurableSet_ball,setIntegral_congr_fun measurableSet_ball heq]
  exact (tube_aff_graph hpos hsR hc₀ hi₀ hN₀ hn₀ ht₀ hF₀ hh₀ hshape₀ hA₀ he ha hcoord₀
    hzero (fun y hy => (hg₀ y (ball_subset_closedBall hy)).1.differentiableAt (by decide))
    (fun _ _ => rfl) hP hmap hc hi hN hn htan hF hh' hshape hcoord t hu' hk htu).2

end RemovableSingularityLean.OneSidedCurvature
