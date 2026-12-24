/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.NHWeakGap
public import RemovableSingularityLean.OneSidedCurvature.NHJacobiPatch
public import RemovableSingularityLean.OneSidedCurvature.NHWeakHeight
import RemovableSingularityLean.OneSidedCurvature.NHGraphFrame
import Mathlib.Tactic.NormNum

/-!
# Weak Jacobi equation for a normal graph between stationary sheets

§2. The base is a compactly contained regular disk in the
stationary window. The test only has compact support relative to the
open disk. The error fields are fixed by the graph before testing.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Frobenius

local notation "D" => fderiv ℝ
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

/-- After orienting the base normal towards the other sheet, its
positive height solves the weak equation with a quadratic flux and
source. The Jacobi potential uses the base shape in the chosen frame. -/
theorem nh_weak_jacobi {M K L : ℝ} (hM : 0 < M) (hK : 0 < K) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {F : E3 → E3 → ℝ} {S T O Ω Λ : Set E3} {l ε r : ℝ}
      {X N : E → E3} {i : E → E →ₗᵢ[ℝ] E3}
      {e : E → E ≃L[ℝ] E} {A : E → Shape} {h : E → ℝ},
    0 < l → IsOpen Ω → (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
    (∀ y z : E3, ∀ t : ℝ, F y (t • z) = |t| * F y z) →
    (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
    (∀ y ∈ Ω, ∀ z : E3, ‖z‖ = 1 → ‖D (Function.uncurry F) (y,z)‖ ≤ L ∧
      ‖D (D (Function.uncurry F)) (y,z)‖ ≤ L ∧ ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (y,z)‖ ≤ L) →
    embedded_surface S → stationary F S O → stationary F T Λ →
    let s := ball (0 : E) r
    let k := closedBall (0 : E) r
    MapsTo X s S → MapsTo X k Ω → (∀ x ∈ s, O ∈ 𝓝 (X x)) →
    (∀ x ∈ k, ContDiffAt ℝ 2 X x) → (∀ x ∈ k, Function.Injective (D X x)) →
    (∀ x ∈ k, ContDiffAt ℝ 1 N x) → (∀ x ∈ k, ‖N x‖ = 1) →
    (∀ x ∈ k, ∀ v, ⟪N x,D X x v⟫ = 0) →
    (∀ x ∈ s, ∀ v, ⟪N x,i x v⟫ = 0) →
    (∀ x ∈ s, HasFDerivAt X ((i x).toContinuousLinearMap.comp (e x).toContinuousLinearMap) x) →
    (∀ x ∈ s, HasFDerivAt N ((i x).toContinuousLinearMap.comp
      ((Matrix.toEuclideanLin (A x)).toContinuousLinearMap.comp (e x).toContinuousLinearMap)) x) →
    (∀ v, ContinuousOn (fun x => i x v) s) →
    (∀ v, ContinuousOn (fun x => (e x).symm v) s) → ContinuousOn A s →
    ContDiffOn ℝ 1 h s → MapsTo (fun x => X x + h x • N x) s T →
    (∀ x ∈ s, Λ ∈ 𝓝 (X x + h x • N x)) →
    (∀ x ∈ s, 0 < h x) → ε ≤ 1/10 →
    (∀ x ∈ s, h x * (1 + ‖A x‖) + ‖gapRaise (e x).symm (D h x)‖ ≤ ε) →
    (∀ x ∈ s, ‖A x‖ ≤ M) → (∀ x ∈ s, ‖gapRaise (e x).symm (D h x)‖ ≤ K*h x) →
    (∀ x ∈ s, closedBall (X x) ε ⊆ Ω) →
    let R := fun x => gapRaise (e x).symm
    let J := gapFrameDensity (Function.uncurry F) X N i A
    let w := gapTestJet R h
    let B := fun x => nhErrorFlux (J x) (w x)
    let c := fun x => nhErrorSource (J x) (w x)
    (∀ x ∈ s, ‖B x‖ + |c x| ≤ C * h x ^ 2) ∧
    ∀ ψ : E → ℝ, HasCompactSupport (s.domRestrict ψ) → ContDiffOn ℝ 1 ψ s →
      let P := nhJacobiPair F X N i A h ψ
      let Z := fun x => -⟪B x,R x (D ψ x)⟫ + c x * ψ x
      IntegrableOn P s (gapParamArea X) ∧ IntegrableOn Z s (gapParamArea X) ∧
      -(∫ x in s, P x ∂gapParamArea X) = (∫ x in s, Z x ∂gapParamArea X) := by
  obtain ⟨C,hC,hweak⟩ := nh_weak_gap hM hK hL
  refine ⟨C,hC,?_⟩
  intro F S T O Ω Λ l ε r X N i e A h hl hopen hb hh hg hu hs hS hT s k hX hpos hΩ
    hc hi hN hn ht hp he hd hframe hinv hA hreg hgraph hΛ hpositive hε hsmall
    hshape hgradient hmargin R J w B c
  have hc' : ContDiffOn ℝ 1 X s := fun x hx =>
    ((hc x (ball_subset_closedBall hx)).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).contDiffWithinAt
  have hN' : ContDiffOn ℝ 1 N s := fun x hx =>
    (hN x (ball_subset_closedBall hx)).contDiffWithinAt
  obtain ⟨hbound,hpair⟩ := hweak (G := Function.uncurry F) (X := X) (n := N)
    (s := s) (h := h) (i := i) (e := e) (A := A) (U := Ω)
    hS hT hh isOpen_ball hc' hN' hreg (fun x hx => hn x (ball_subset_closedBall hx))
    hp he hd hframe hinv hA hX hgraph hpositive hε hsmall hshape hgradient hopen
    hg hu hmargin hΩ hΛ
  refine ⟨hbound,?_⟩
  intro ψ hk hv P Z
  obtain ⟨hY,hZ,hint⟩ := hpair ψ hk hv
  obtain ⟨hP,hid⟩ := nh_jacobi_integral hl hb (fun y _ => hh y) hg hs hS hopen hΩ hX hpos
    hc hi hN hn ht he hd hp hreg hv hk hY
  exact ⟨hP,hZ,(congrArg Neg.neg hid).trans hint⟩

end RemovableSingularityLean.OneSidedCurvature

/-!
## Jacobi identification for an existing normal height

§2. Use the same height, moving frame and error fields
in both weak formulas. No new choice of an intersection is made.
-/

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "W" => EuclideanSpace ℝ (Fin 3)

/-- The weak equation in Jacobi form with the original error fields. -/
@[expose] def nhHeightJacobi (G : W × W → ℝ) (X N : E → W) (h : E → ℝ)
    (V : Set E) (C : ℝ) : Prop :=
  ∃ (j : E → E →ₗᵢ[ℝ] W) (e : E → E ≃L[ℝ] E),
    (∀ x ∈ V, HasFDerivAt X ((j x).toContinuousLinearMap.comp (e x).toContinuousLinearMap) x) ∧
    let R' := fun x => gapRaise (e x).symm
    let f := gapFrameDensity G X N j (gapShape N j e)
    let w := gapTestJet R' h
    let B := fun x => nhErrorFlux (f x) (w x)
    let c := fun x => nhErrorSource (f x) (w x)
    (∀ x ∈ V, ‖B x‖ + |c x| ≤ C * h x ^ 2) ∧
    ∀ ψ : E → ℝ, HasCompactSupport (V.domRestrict ψ) → ContDiffOn ℝ 1 ψ V →
      let Z := nhJacobiPair (Function.curry G) X N j (gapShape N j e) h ψ
      let Z' := fun x => -⟪B x,R' x (D ψ x)⟫ + c x * ψ x
      IntegrableOn Z V (gapParamArea X) ∧ IntegrableOn Z' V (gapParamArea X) ∧
      -(∫ x in V, Z x ∂gapParamArea X) = (∫ x in V, Z' x ∂gapParamArea X)


variable {G : W × W → ℝ} {S O Ω : Set W} {X N : E → W} {r l C : ℝ} {h : E → ℝ}
local notation "U" => ball (0 : E) r
local notation "K" => closedBall (0 : E) r

/-- Identify the distribution of an already chosen height on the
stationary base. The shape coefficients use its own unit normal. -/
theorem nh_height_pair
    (hl : 0 < l) (hb : ∀ y ∈ Ω, ∀ n : W, ‖n‖ = 1 → l ≤ G (y,n))
    (hh : ∀ y ∈ Ω, ∀ (z : W) (t : ℝ), G (y,t • z) = |t| * G (y,z))
    (hg : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 G (y,z))
    (hs : embedded_surface S) (hstat : stationary (Function.curry G) S O)
    (hopen : IsOpen Ω) (hO : ∀ x ∈ U, O ∈ 𝓝 (X x))
    (hX : MapsTo X U S) (hpos : MapsTo X K Ω)
    (hc : ∀ x ∈ K, ContDiffAt ℝ 2 X x) (hi : ∀ x ∈ K, Function.Injective (D X x))
    (hN : ∀ x ∈ K, ContDiffAt ℝ 1 N x) (hn : ∀ x ∈ K, ‖N x‖ = 1)
    (ht : ∀ x ∈ K, ∀ v, ⟪N x,D X x v⟫ = 0)
    (hu : ContDiffOn ℝ 1 h U) (hweak : nhHeightDefect G X N h U C) :
    nhHeightJacobi G X N h U C := by
  obtain ⟨j,e,hj,hbound,hpair⟩ := hweak
  have hp (x) (hx : x ∈ U) (v) : ⟪N x,j x v⟫ = 0 := by
    have he := ht x (ball_subset_closedBall hx) ((e x).symm v)
    rw [(hj x hx).fderiv] at he
    change ⟪N x,j x (e x ((e x).symm v))⟫ = 0 at he
    rwa [ContinuousLinearEquiv.apply_symm_apply] at he
  have hd (x) (hx : x ∈ U) := hasFDerivAt_gapShape
    ((hN x (ball_subset_closedBall hx)).differentiableAt one_ne_zero)
    ((isOpen_ball.eventually_mem hx).mono fun y hy => hn y (ball_subset_closedBall hy)) (hp x hx) e
  refine ⟨j,e,hj,hbound,?_⟩
  intro ψ hk hv P Z
  obtain ⟨hY,hZ,hint⟩ := hpair ψ hk hv
  obtain ⟨hP,hid⟩ := nh_jacobi_integral (F := Function.curry G) hl hb hh hg hs hstat hopen hO
    hX hpos hc hi hN hn ht hj hd hp hu hv hk hY
  exact ⟨hP,hZ,(congrArg Neg.neg hid).trans hint⟩

end RemovableSingularityLean.OneSidedCurvature

/-!
## Weak Jacobi equation of the absolute normal height

§2. Choose the signed intersection of the
two ordered graphs and use its absolute value as the height. The
normal is oriented by that same sign on the whole disk.
-/

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "W" => EuclideanSpace ℝ (Fin 3)
local notation "Ω" => ball (0 : W) 1

/-- All estimates and the weak equation refer to the normal height
whose value at the center is the prescribed signed displacement. -/
theorem nh_weak_height_jacobi {l L r R ε : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hr : 0 < r) (hrR : r < R) (hR : R < 1) (hε : 0 < ε) (hε' : ε ≤ 1/10) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ (F : W → W → ℝ),
      (∀ y ∈ Ω, ∀ n : W, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y : W, ∀ (z : W) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ x ∈ Ω, ∀ n : W, ‖n‖ = 1 → ‖D (Function.uncurry F) (x,n)‖ ≤ L ∧
        ‖D (D (Function.uncurry F)) (x,n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ L) →
      (∀ y ∈ Ω, ∀ n : W, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
    ∀ (q n : W) (T : ℝ) (i : E →ₗᵢ[ℝ] W) (u v : E → ℝ),
      0 < T → T ≤ 1 → ‖n‖ = 1 → (∀ w, ⟪n,i w⟫ = 0) →
      dt_solution F q n T i (1/4) u → dt_solution F q n T i (1/4) v →
      ((∀ y ∈ ball 0 1, u y < v y) ∨ ∀ y ∈ ball 0 1, v y < u y) →
      ∀ s : ℝ, 0 + s • graphNormalHorizontal (D u 0) ∈ ball (0 : E) 1 →
      u 0 + s * graphNormalVertical (D u 0) = v (0 + s • graphNormalHorizontal (D u 0)) →
      |s| ≤ δ →
      let X := fun x => i x + u x • n
      let Y := fun x => i x + v x • n
      let V := ball (0 : E) r
      let G := chartScale (Function.uncurry F) q T
      ∀ (S S' O O' : Set W),
        embedded_surface S → stationary (fun y z => G (y,z)) S O → stationary (fun y z => G (y,z)) S' O' →
        MapsTo X V S → MapsTo Y (ball 0 R) S' →
        (∀ x ∈ V, O ∈ 𝓝 (X x)) → (∀ x ∈ ball 0 R, O' ∈ 𝓝 (Y x)) →
        (∀ x ∈ V, closedBall (X x) ε ⊆ (fun y : W => q + T • y) ⁻¹' Ω) →
        ∃ (t : E → ℝ) (a : ℝ), t 0 = s ∧ nhCross u v t r R ∧ |a| = 1 ∧
        (∀ x ∈ V, |t x| = a * t x) ∧
        let h := fun x => |t x|
        let N := fun x => a • (i (graphNormalHorizontal (D u x)) + graphNormalVertical (D u x) • n)
        nhHeightJacobi G X N h V C := by
  obtain ⟨C,d,hC,hd,hweak⟩ := nh_weak_height hl hL hr hrR hR hε hε'
  obtain ⟨H,hH,hfield⟩ := nh_field hl hL (hr.trans hrR) hR
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1 : ℝ)/2 < 1)
  refine ⟨C,d,hC,hd,?_⟩
  intro F hb hh hf hu hell q n T i u v ht ht' hn hi h₁ h₂ ho s hz he hs X Y V G S S' O O'
    hsBase hS hS' hX hY hO hO' hmargin
  obtain ⟨t,a,ht₀,hcross,ha,hsign,hpair⟩ :=
    hweak F hh hf hu hell q n T i u v ht ht' hn hi h₁ h₂ ho s hz he hs
      S S' O O' hS hS' hX hY hO hO' hmargin
  refine ⟨t,a,ht₀,hcross,ha,hsign,?_⟩
  let h := fun x => |t x|
  let N := fun x => a • (i (graphNormalHorizontal (D u x)) + graphNormalVertical (D u x) • n)
  obtain ⟨hpd,_,_,hp,hd',_⟩ := hfield F (fun y _ => hh y) hf hu hell q n T i u ht ht' hn hi h₁
  obtain ⟨hcX,hcN,hunit,j,e,hperp,hj,_⟩ :=
    nh_graph_frame (u := u) (r := R) hn hi ha hH
      (fun x hx => h₁.1 x (ball_subset_ball hR.le hx)) hpd hp hd'
  have hsub : closedBall (0 : E) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have hDX (x) (hx : x ∈ ball (0 : E) R) :
      HasFDerivAt X ((j x).toContinuousLinearMap.comp (e x).toContinuousLinearMap) x := hj x hx
  have hscale : Continuous (fun y : W => q + T • y) :=
    continuous_const.add (continuous_id.const_smul T)
  have hdom : IsOpen ((fun y : W => q + T • y) ⁻¹' Ω) := isOpen_ball.preimage hscale
  refine nh_height_pair («Ω» := (fun y : W => q + T • y) ⁻¹' Ω) (G := G) (X := X) (N := N) (h := h)
    hl (fun y hx => hb (q+T • y) hx) (fun y _ => hh (q+T • y))
    (fun y hx z hz' => contDiffAt_chartScale (F := Function.uncurry F) (p := (y,z)) (x₀ := q) (t := T)
      (hf _ hx z hz')) hsBase hS hdom hO hX
    (fun x hx => h₁.2.2.1 x (ball_subset_ball hR.le (hsub hx)))
    (fun _ hx => hcX.contDiffAt (isOpen_ball.mem_nhds (hsub hx))) ?_
    (fun _ hx => hcN.contDiffAt (isOpen_ball.mem_nhds (hsub hx)))
    (fun _ hx => hunit _ (hsub hx)) ?_ ?_ hpair
  · intro x hx
    rw [(hDX x (hsub hx)).fderiv]
    exact (j x).injective.comp (e x).injective
  · intro x hx w
    rw [(hDX x (hsub hx)).fderiv]
    exact hperp x (hsub hx) (e x w)
  · apply isOpen_ball.contDiffOn_iff.mpr
    intro x hx
    have hc : ContDiffAt ℝ 1 (fun y => a * t y) x := contDiffAt_const.mul (hcross x hx).1
    exact hc.congr_of_eventuallyEq ((isOpen_ball.eventually_mem hx).mono hsign)

end RemovableSingularityLean.OneSidedCurvature
