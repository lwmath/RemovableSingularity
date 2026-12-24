/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.NHNormalSobolev
public import RemovableSingularityLean.OneSidedCurvature.NHWeakGap
public import RemovableSingularityLean.LocalGeometry.LogGapShape
public import RemovableSingularityLean.LocalGeometry.ChartScale
import RemovableSingularityLean.OneSidedCurvature.NHGraphFrame
import RemovableSingularityLean.LocalGeometry.ChartScaleBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak equation for the absolute height of the chosen intersection

§2. In graph units the two stationary patches
are tested with the same rescaled integrand. The sign of the central
intersection orients the normal towards the other sheet. The scale of
the positive height controls the size of the full tangential jet.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Metric MeasureTheory Filter Topology InnerProductSpace
open scoped ENNReal RealInnerProductSpace ContDiff Matrix.Norms.Frobenius

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "W" => EuclideanSpace ℝ (Fin 3)
local notation "Ω" => ball (0 : W) 1
local notation "D" => fderiv ℝ
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

private theorem nh_graph_meeting {u v t : E → ℝ} {a r R : ℝ} (n : W) (i : E →ₗᵢ[ℝ] W)
    (hc : nhCross u v t r R) (ha : |a| = 1)
    (hs : ∀ x ∈ ball 0 r, |t x| = a * t x) :
    let X := fun x => i x + u x • n
    let N := fun x => a • (i (graphNormalHorizontal (D u x)) + graphNormalVertical (D u x) • n)
    let Y := fun x => i x + v x • n
    ∀ x ∈ ball 0 r, ∃ z ∈ ball 0 R, X x + |t x| • N x = Y z := by
  intro X N Y x hx
  obtain ⟨_,hz,he,_⟩ := hc x hx
  let P := graphNormalHorizontal (D u x)
  let d := graphNormalVertical (D u x)
  have he' : v (x + t x • P) = u x + t x*d := he.symm
  have ha' : a*a = 1 := by rw [← sq,← sq_abs,ha,one_pow]
  have hta : |t x| * a = t x := by rw [hs x hx,mul_right_comm,ha',one_mul]
  refine ⟨x+t x • P,hz,?_⟩
  change i x + u x • n + |t x| • (a • (i P + d • n)) =
    i (x+t x • P) + v (x+t x • P) • n
  rw [he',smul_smul,hta,smul_add,smul_smul,map_add,map_smul,add_smul,add_add_add_comm]

private theorem nh_graph_small {h : E → ℝ} {e : E → E ≃L[ℝ] E} {A : E → Shape}
    {s : Set E} {K M b ε : ℝ} (hK : 0 < K) (hM : 0 < M) (hb : 0 < b)
    (hs : b ≤ ε / (K*(1+M+1)))
    (hh : ∀ x ∈ s, b ≤ K*h x ∧ h x ≤ K*b ∧ ‖D h x‖ ≤ K*b)
    (hA : ∀ x ∈ s, ‖A x‖ ≤ M)
    (he : ∀ x ∈ s, ‖(e x).symm.toContinuousLinearMap‖ ≤ 1) :
    (∀ x ∈ s, 0 < h x) ∧
    (∀ x ∈ s, h x * (1 + ‖A x‖) + ‖gapRaise (e x).symm (D h x)‖ ≤ ε) ∧
    (∀ x ∈ s, ‖gapRaise (e x).symm (D h x)‖ ≤ (K*K)*h x) := by
  have hpos (x) (hx : x ∈ s) : 0 < h x :=
    pos_of_mul_pos_right (hb.trans_le (hh x hx).1) hK.le
  have hgrad (x) (hx : x ∈ s) : ‖gapRaise (e x).symm (D h x)‖ ≤ K*b := by
    change ‖(toDual ℝ E).symm ((D h x).comp (e x).symm.toContinuousLinearMap)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact ((D h x).opNorm_comp_le _).trans ((mul_le_of_le_one_right
      (norm_nonneg _) (he x hx)).trans (hh x hx).2.2)
  refine ⟨hpos,?_,?_⟩
  · intro x hx
    have hu := (le_div_iff₀ (by positivity : 0 < K*(1+M+1))).mp hs
    have hl := mul_le_mul (hh x hx).2.1 (add_le_add_right (hA x hx) 1)
      (by positivity) (mul_pos hK hb).le
    linarith only [hu,hl,hgrad x hx]
  · intro x hx
    rw [mul_assoc]
    exact (hgrad x hx).trans (mul_le_mul_of_nonneg_left (hh x hx).1 hK.le)

private theorem nh_rescaled_higher {F : W → W → ℝ} {q : W} {T L : ℝ}
    (ht : T ∈ Icc (0 : ℝ) 1)
    (hf : ∀ x ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,z))
    (hu : ∀ x ∈ Ω, ∀ n : W, ‖n‖ = 1 → ‖D (Function.uncurry F) (x,n)‖ ≤ L ∧
      ‖D (D (Function.uncurry F)) (x,n)‖ ≤ L ∧ ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ L) :
    let G := chartScale (Function.uncurry F) q T
    ∀ x ∈ (fun y : W => q + T • y) ⁻¹' Ω, ∀ n : W, ‖n‖ = 1 →
      ‖D G (x,n)‖ ≤ L ∧ ‖D (D G) (x,n)‖ ≤ L ∧ ‖iteratedFDeriv ℝ 3 G (x,n)‖ ≤ L := by
  intro G x hx n hn
  have hc := hf _ hx n (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  have hd (j : ℕ) (hj : j ≤ 3) :=
    norm_iteratedFDeriv_chartScale_le (x₀ := q) (p := (x,n)) ht hc hj
  have h₁ := hd 1 (by decide)
  have h₂ := hd 2 (by decide)
  simp only [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one] at h₁ h₂
  obtain ⟨h₁',h₂',h₃'⟩ := hu _ hx n hn
  exact ⟨h₁.trans h₁',h₂.trans h₂',(hd 3 le_rfl).trans h₃'⟩

/-- The parameterization, its frame and the tested weak equation use
the same normal field and the same absolute height. -/
@[expose] def nhHeightDefect (G : W × W → ℝ) (X N : E → W) (h : E → ℝ)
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
      let Z := fun x => D (D (f x)) 0 (w x) (gapTestJet R' ψ x)
      let Z' := fun x => -⟪B x,R' x (D ψ x)⟫ + c x * ψ x
      IntegrableOn Z V (gapParamArea X) ∧ IntegrableOn Z' V (gapParamArea X) ∧
      -(∫ x in V, Z x ∂gapParamArea X) = (∫ x in V, Z' x ∂gapParamArea X)

private theorem nh_weak_lift {H K L : ℝ} (hH : 0 < H) (hK : 0 < K) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {u v t : E → ℝ} {a r R b γ ε : ℝ} {n : W} {i : E →ₗᵢ[ℝ] W}
      {S S' O O' U : Set W} {G : W × W → ℝ},
      ‖n‖ = 1 → (∀ w, ⟪n,i w⟫ = 0) → |a| = 1 → nhCross u v t r R →
      0 < b → b ≤ ε / (K*(1+4*H+1)) → ε ≤ 1/10 →
      let X := fun x => i x + u x • n
      let Y := fun x => i x + v x • n
      let V := ball (0 : E) r
      let P := fun x => graphNormalHorizontal (D u x)
      let d := fun x => graphNormalVertical (D u x)
      let h := fun x => |t x|
      let N := fun x => a • (i (P x) + d x • n)
      (∀ x ∈ V, h x = a*t x) →
      (∀ x ∈ V, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ V, ContDiffAt ℝ 1 P x ∧ ContDiffAt ℝ 1 d x) →
      nhBound V γ H (D P) → nhBound V γ H (D d) →
      (∀ x ∈ V, ContDiffAt ℝ 1 h x) →
      (∀ x ∈ V, b ≤ K*h x ∧ h x ≤ K*b ∧ ‖D h x‖ ≤ K*b) →
      stationary (fun y z => G (y,z)) S O → stationary (fun y z => G (y,z)) S' O' →
      (∀ (y z : W) (τ : ℝ), G (y,τ • z) = |τ| * G (y,z)) →
      MapsTo X V S → MapsTo Y (ball 0 R) S' →
      (∀ x ∈ V, O ∈ 𝓝 (X x)) → (∀ x ∈ ball 0 R, O' ∈ 𝓝 (Y x)) →
      IsOpen U → (∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 G (y,z)) →
      (∀ y ∈ U, ∀ z : W, ‖z‖ = 1 → ‖D G (y,z)‖ ≤ L ∧
        ‖D (D G) (y,z)‖ ≤ L ∧ ‖iteratedFDeriv ℝ 3 G (y,z)‖ ≤ L) →
      (∀ x ∈ V, closedBall (X x) ε ⊆ U) → nhHeightDefect G X N h V C := by
  obtain ⟨C,hC,hweak⟩ := nh_weak_gap (by positivity : 0 < 4*H) (mul_pos hK hK) hL
  refine ⟨C,hC,?_⟩
  intro u v t a r R b γ ε n i S S' O O' U G hn hi ha hcross hb hs hε X Y V P d h N
    hsign hu hpd hp hd hc hsize hS hS' hhom hX hY hO hO' hdom hreg hder hmargin
  obtain ⟨hcX,hcN,hunit,j,e,hperp,hj,hN,hjf,hef,hA,hshape,hinv⟩ :=
    nh_graph_frame (u := u) (r := r) hn hi ha hH hu hpd hp hd
  obtain ⟨hpos,hsmall,hg⟩ := nh_graph_small (h := h) (e := e) (A := gapShape N j e)
    hK (by positivity : 0 < 4*H) hb hs hsize hshape hinv
  have hmeet := nh_graph_meeting n i hcross ha hsign
  have him (x) (hx : x ∈ V) : X x + h x • N x ∈ S' ∧ O' ∈ 𝓝 (X x + h x • N x) := by
    obtain ⟨z,hz',he'⟩ := hmeet x hx
    change X x + h x • N x = Y z at he'
    rw [he']
    exact ⟨hY hz',hO' z hz'⟩
  refine ⟨j,e,hj,?_⟩
  exact hweak (G := G) (X := X) (n := N) (i := j) (e := e) (A := gapShape N j e)
    (s := V) (h := h) (U := U) hS hS' hhom isOpen_ball (hcX.of_le (by decide)) hcN
    (isOpen_ball.contDiffOn_iff.mpr hc) hunit hperp hj hN hjf hef hA
    hX (fun x hx => (him x hx).1) hpos hε hsmall hshape hg hdom
    hreg hder hmargin hO (fun x hx => (him x hx).2)

private theorem nh_weak_profile {l L r R : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hr : 0 < r) (hrR : r < R) (hR : R < 1) :
    ∃ K d : ℝ, 0 < K ∧ 0 < d ∧
    ∀ (F : W → W → ℝ),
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
      |s| ≤ d →
      ∃ (t : E → ℝ) (a : ℝ), t 0 = s ∧ nhCross u v t r R ∧ |a| = 1 ∧ 0 < |s| ∧
      let h := fun x => |t x|
      let V := ball (0 : E) r
      (∀ x ∈ V, h x = a*t x) ∧ (∀ x ∈ V, ContDiffAt ℝ 1 h x) ∧
      (∀ x ∈ V, |s| ≤ K*h x ∧ h x ≤ K*|s| ∧ ‖D h x‖ ≤ K*|s|) := by
  obtain ⟨K,d,hK,hd,_,_,hheight⟩ := nh_normal_sobolev hl hL hr hrR hR
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1 : ℝ)/2 < 1)
  refine ⟨K,d,hK,hd,?_⟩
  intro F hh hf hu hell q n T i u v ht ht' hn hi h₁ h₂ ho s hz he hs
  obtain ⟨hb,t,ht₀,hcross,hmin,hupper,hgrad,_,_,_,a,ha,hor,_⟩ :=
    hheight F (fun y _ => hh y) hf hu hell q n T i u v ht ht' hn hi h₁ h₂ ho s hz he hs
  refine ⟨t,a,ht₀,hcross,ha,hb,fun x hx => (hor x hx).1,fun x hx => (hmin x hx).1,?_⟩
  intro x hx
  refine ⟨(hmin x hx).2,?_,hgrad.1 x hx⟩
  simpa only [Real.norm_eq_abs,abs_abs] using hupper.1 x hx

/-- The two lifted graph images need only lie in stationary sheets on
their working domains. No normal lift or first variation is supplied. -/
theorem nh_weak_height {l L r R ε : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hr : 0 < r) (hrR : r < R) (hR : R < 1) (hε : 0 < ε) (hε' : ε ≤ 1/10) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ (F : W → W → ℝ),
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
        stationary (fun y z => G (y,z)) S O → stationary (fun y z => G (y,z)) S' O' →
        MapsTo X V S → MapsTo Y (ball 0 R) S' →
        (∀ x ∈ V, O ∈ 𝓝 (X x)) → (∀ x ∈ ball 0 R, O' ∈ 𝓝 (Y x)) →
        (∀ x ∈ V, closedBall (X x) ε ⊆ (fun y : W => q + T • y) ⁻¹' Ω) →
        ∃ (t : E → ℝ) (a : ℝ), t 0 = s ∧ nhCross u v t r R ∧ |a| = 1 ∧
        (∀ x ∈ V, |t x| = a * t x) ∧
        let h := fun x => |t x|
        let N := fun x => a • (i (graphNormalHorizontal (D u x)) + graphNormalVertical (D u x) • n)
        nhHeightDefect G X N h V C := by
  have hr' := hrR.trans hR
  have hγ : (0 : ℝ) < 1/2 := by norm_num
  have hγ' : (1 : ℝ)/2 < 1 := by norm_num
  obtain ⟨H,hH,hfield⟩ := nh_field hl hL hr hr' hγ hγ'
  obtain ⟨K,d,hK,hd,hheight⟩ := nh_weak_profile hl hL hr hrR hR
  obtain ⟨C,hC,hweak⟩ := nh_weak_lift hH hK hL
  refine ⟨C,min d (ε / (K*(1+4*H+1))),hC,lt_min hd (by positivity),?_⟩
  intro F hh hf hu hell q n T i u v ht ht' hn hi h₁ h₂ ho s hz he hs X Y V G S S' O O'
    hS hS' hX hY hO hO' hmargin
  obtain ⟨t,a,ht₀,hcross,ha,hb,hsign,hmin,hsize⟩ :=
    hheight F hh hf hu hell q n T i u v ht ht' hn hi h₁ h₂ ho s hz he (hs.trans (min_le_left ..))
  refine ⟨t,a,ht₀,hcross,ha,hsign,?_⟩
  obtain ⟨hpd,_,_,hp,hd',_⟩ := hfield F (fun y _ => hh y) hf hu hell q n T i u ht ht' hn hi h₁
  have hscale : Continuous (fun y : W => q + T • y) :=
    continuous_const.add (continuous_id.const_smul T)
  have hdom : IsOpen ((fun y : W => q + T • y) ⁻¹' Ω) := isOpen_ball.preimage hscale
  exact hweak (u := u) (v := v) (t := t) (G := G) (i := i) (γ := 1/2)
    (U := (fun y : W => q + T • y) ⁻¹' Ω) hn hi ha hcross hb
    (hs.trans (min_le_right ..)) hε' hsign (fun x hx => h₁.1 x (ball_subset_ball hr'.le hx))
    hpd hp hd' hmin hsize hS hS'
    (fun y z τ => hh (q+T • y) z τ) hX hY hO hO' hdom
    (fun y hx z hz' => contDiffAt_chartScale (F := Function.uncurry F) (p := (y,z)) (x₀ := q) (t := T)
      (hf _ hx z hz')) (nh_rescaled_higher (F := F) (q := q) (T := T) ⟨ht.le,ht'⟩ hf hu) hmargin

end RemovableSingularityLean.OneSidedCurvature
