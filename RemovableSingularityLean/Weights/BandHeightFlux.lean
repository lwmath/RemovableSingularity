/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.NHBandResidual
public import RemovableSingularityLean.Weights.BandProductTrace
public import RemovableSingularityLean.LocalGeometry.JOTranslateDeriv
public import RemovableSingularityLean.LocalGeometry.SVLipBase
public import RemovableSingularityLean.LocalGeometry.NHWeakRuleBase
import RemovableSingularityLean.LocalGeometry.JOTranslateTrace
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Ring
import RemovableSingularityLean.OneSidedCurvature.HigherConnection

/-!
# The coordinate flux of a regular tangent vector field

§6. In the divergence of a single frame
component, the derivative of the area cancels the tangential
derivative of the reciprocal vectors. The normal derivative vanishes
by homogeneity.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {E : Fin 2 → Plane → E3}
  {Q : E3 →L[ℝ] Plane} {x : Plane}

local notation "Z" => (fun y => (X y, N y))
local notation "Y₀" => joDual X
local notation "ρ" => joArea X

/-- Coordinate coefficients with respect to Lebesgue measure on the disk. -/
@[expose] noncomputable def bandFrameFlux (F : E3 → E3 → ℝ)
    (X N V : Plane → E3) (i : Fin 2) (x : Plane) : ℝ :=
  joArea X x * joP F (X x,N x) (joDual X i x) (V x)

theorem band_frame_flux_smooth (hc : ContDiffAt ℝ 2 X x)
    (hi : Function.Injective (D X x)) (hN : ContDiffAt ℝ 1 N x) (hn : ‖N x‖ = 1)
    (ht : ∀ i, ⟪N x,D X x (b i)⟫ = 0)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    {V : Plane → E3} (hV : ContDiffAt ℝ 1 V x) (i : Fin 2) :
    ContDiffAt ℝ 1 (bandFrameFlux F X N V i) x := by
  obtain ⟨_,hy,hd⟩ := jo_dual hc hi ht
  have ha := (jo_area (Y := Y₀) hc hn ht hy hd).2.1
  exact ha.mul (((jo_fields_smooth hc hi ht hN hg).2 i).clm_apply hV)

theorem band_frame_flux_div (hc : ContDiffAt ℝ 2 X x)
    (hi : ∀ᶠ y in 𝓝 x, Function.Injective (D X y))
    (hN : ContDiffAt ℝ 1 N x) (hn : ‖N x‖ = 1)
    (ht : ∀ᶠ y in 𝓝 x, ∀ i, ⟪N y, D X y (b i)⟫ = 0)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    (hh : ∀ (z : E3) (t : ℝ), F (X x) (t • z) = |t| * F (X x) z)
    (hq : ∀ v, Q (D X x v) = v)
    {e : Fin 2 → E3} (he : Orthonormal ℝ e) (hT : ∀ i, ⟪N x,e i⟫ = 0)
    {V : Plane → E3} (hV : ContDiffAt ℝ 1 V x) :
    (∑ i, D (bandFrameFlux F X N V i) x (b i)) =
      ρ x * joDiv F (Z x) e (fun i => D N x (Q (e i))) (V x)
        (fun i => D V x (Q (e i))) := by
  obtain ⟨_,hy,hd⟩ := jo_dual hc hi.self_of_nhds ht.self_of_nhds
  obtain ⟨_,ha,hρ⟩ := jo_area (Y := Y₀) hc hn ht.self_of_nhds hy hd
  let L := (D (joP F) (Z x)).comp ((ContinuousLinearMap.id ℝ E3).prod ((D N x).comp Q))
  let R : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
    (compL ℝ E3 (E3 →L[ℝ] ℝ) ℝ (apply ℝ ℝ (V x))).comp L
  have h₁ := jo_dual_trace hn ht.self_of_nhds hy hd he hT R
  have h₂ := jo_dual_shape hn ht.self_of_nhds hy hd he hT (joP F (Z x)) ((D V x).comp Q)
  change (∑ i, D (joP F) (Z x) (D X x (b i),D N x (Q (D X x (b i))))
      (Y₀ i x) (V x)) = ∑ i, D (joP F) (Z x) (e i,D N x (Q (e i))) (e i) (V x) at h₁
  simp only [comp_apply,hq] at h₂
  simp only [hq] at h₁
  have hf i : D (bandFrameFlux F X N V i) x (b i) =
      ρ x * joP F (Z x) (Y₀ i x) (D V x (b i)) +
      D (fun y => ρ y • joP F (Z y) (Y₀ i y)) x (b i) (V x) := by
    have hu := ha.smul ((jo_fields_smooth hc hi.self_of_nhds ht.self_of_nhds hN hg).2 i)
    have h := (hu.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hV.differentiableAt one_ne_zero).hasFDerivAt
    exact DFunLike.congr_fun h.fderiv (b i)
  unfold joDiv
  rw [← h₁, ← h₂]
  simp only [hf, jo_translate_p hc hi hN hn ht hg hh ha, hρ,
    Fin.sum_univ_two, hc.isSymmSndFDerivAt (by norm_num) (b 1) (b 0)]
  ring

end RemovableSingularityLean.Weights

/-!
## Contracting the weak frame derivatives

§6. In an orthonormal frame the connection
matrix is skew. Its contribution to the differentiated flux is
therefore the connection term in the covariant Hessian.
-/

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {E : Fin 2 → Plane → E3}
  {Q : E3 →L[ℝ] Plane} {x : Plane}

local notation "Z" => (fun y => (X y,N y))
local notation "Y₀" => joDual X
local notation "ρ" => joArea X
local notation "f₀" => (fun j => E j x)

private theorem band_flux_coords (q : Fin 2 → ℝ) :
    ∃ L : Plane →L[ℝ] ℝ, (∀ v, L v = ∑ k, (b).repr v k * q k) ∧ ∀ i, L (b i) = q i := by
  let L := toDual ℝ Plane (∑ k, q k • b k)
  have hl (v) : L v = ∑ k, (b).repr v k * q k := by
    simp only [L, toDual_apply_apply, sum_inner, real_inner_smul_left,
      OrthonormalBasis.repr_apply_apply, mul_comm]
  refine ⟨L,hl,fun i => ?_⟩
  simp only [hl, OrthonormalBasis.repr_apply_apply, orthonormal_iff_ite.mp (b).orthonormal,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem band_flux_partial (hc : ContDiffAt ℝ 2 X x)
    (hi : Function.Injective (D X x)) (hn : ‖N x‖ = 1)
    (ht : ∀ i, ⟪N x,D X x (b i)⟫ = 0)
    (hq : ∀ v, Q (D X x v) = v)
    {e : Fin 2 → E3} (he : Orthonormal ℝ e) (hT : ∀ i, ⟪N x,e i⟫ = 0)
    (P : E3 →L[ℝ] E3 →L[ℝ] ℝ) (V : E3) (q : Fin 2 → ℝ) :
    (∑ i, P (Y₀ i x) V * q i) =
      ∑ i, P (e i) V * (∑ k, (b).repr (Q (e i)) k * q k) := by
  obtain ⟨_,hy,hd⟩ := jo_dual hc hi ht
  obtain ⟨L,hl,hb⟩ := band_flux_coords q
  have h := jo_dual_shape hn ht hy hd he hT P ((L.comp Q).smulRight V)
  refine Eq.trans ?_ (Eq.trans h ?_)
  · refine Finset.sum_congr rfl fun i _ => ?_
    change P (Y₀ i x) V * q i = P (Y₀ i x) (L (Q (D X x (b i))) • V)
    rw [hq, hb, map_smul, smul_eq_mul, mul_comm]
  · refine Finset.sum_congr rfl fun i _ => ?_
    change P (e i) (L (Q (e i)) • V) = _
    rw [hl, map_smul, smul_eq_mul, mul_comm]

private theorem band_flux_column (hN : DifferentiableAt ℝ N x) (hn : ‖N x‖ = 1)
    (hE : ∀ j, DifferentiableAt ℝ (E j) x)
    (he : ∀ᶠ y in 𝓝 x, Orthonormal ℝ (fun i => E i y))
    (hT : ∀ᶠ y in 𝓝 x, ∀ i, ⟪N y,E i y⟫ = 0)
    (R : E3 →L[ℝ] ℝ) (hr : R (N x) = 0) (p : Fin 2 → ℝ)
    (dp : Fin 2 → Fin 2 → ℝ) (Q : E3 →L[ℝ] Plane) (i : Fin 2) :
    (∑ j, R (E j x) * (∑ k, (b).repr (Q (E i x)) k * dp k j)) +
      (∑ j, R (D (E j) x (Q (E i x))) * p j) =
      R (nhHessianColumn Q E x p dp i) := by
  let v := Q (E i x)
  have hΓ := higher_connection_skew hE he v
  have hz (k) : higherConnection E x v k k = 0 := by linarith [hΓ k k]
  simp only [nhHessianColumn, higher_frame_split hn hN hE he.self_of_nhds hT, map_sub,
    map_add, map_smul, smul_eq_mul, hr, mul_zero, sub_zero, Fin.sum_univ_two]
  simp only [show Q (E i x) = v from rfl, hz, hΓ 1 0]
  ring

theorem band_frame_flux_trace (hc : ContDiffAt ℝ 2 X x)
    (hi : ∀ᶠ y in 𝓝 x, Function.Injective (D X y))
    (hN : ContDiffAt ℝ 1 N x) (hn : ‖N x‖ = 1)
    (ht : ∀ᶠ y in 𝓝 x, ∀ i, ⟪N y, D X y (b i)⟫ = 0)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    (hh : ∀ (z : E3) (t : ℝ), F (X x) (t • z) = |t| * F (X x) z)
    (hq : ∀ v, Q (D X x v) = v)
    (hE : ∀ j, ContDiffAt ℝ 1 (E j) x)
    (he : ∀ᶠ y in 𝓝 x, Orthonormal ℝ (fun i => E i y))
    (hT : ∀ᶠ y in 𝓝 x, ∀ i, ⟪N y,E i y⟫ = 0)
    (p : Fin 2 → ℝ) (dp : Fin 2 → Fin 2 → ℝ) :
    (∑ i, ∑ j, (bandFrameFlux F X N (E j) i x * dp i j +
      D (bandFrameFlux F X N (E j) i) x (b i) * p j)) =
      ρ x * joDiv F (Z x) f₀ (fun i => D N x (Q (E i x))) (∑ j, p j • E j x)
        (nhHessianColumn Q E x p dp) := by
  have h₁ (j) := band_frame_flux_div hc hi hN hn ht hg hh hq
    he.self_of_nhds hT.self_of_nhds (hE j)
  have h₂ (j) := band_flux_partial hc hi.self_of_nhds hn ht.self_of_nhds hq
    he.self_of_nhds hT.self_of_nhds (joP F (Z x)) (E j x) (fun i => dp i j)
  have h₃ (i) := band_flux_column (hN.differentiableAt one_ne_zero) hn
    (fun j => (hE j).differentiableAt one_ne_zero) he hT (joP F (Z x) (E i x))
    (joP_radial hg hh (E i x)).2 p dp Q i
  have hb (j) : (∑ i, bandFrameFlux F X N (E j) i x * dp i j) =
      ρ x * ∑ i, joP F (Z x) (E i x) (E j x) *
        (∑ k, (b).repr (Q (E i x)) k * dp k j) := by
    simp only [bandFrameFlux, mul_assoc, ← Finset.mul_sum, h₂]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, h₁, hb]
  unfold joDiv
  simp only [← h₃, map_add, map_smul, smul_eq_mul, Fin.sum_univ_two]
  ring

end RemovableSingularityLean.Weights

/-!
## Weak divergence in a moving orthonormal frame

§6. Compact tests see the covariant Hessian
built from the given weak derivatives of the first-order components.
-/

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {E : Fin 2 → Plane → E3}
  {Q : E3 →L[ℝ] Plane} {x : Plane}

variable {r : ℝ} {q : ℝ≥0∞}
local notation "K" => closedBall (0:Plane) r
local notation "U" => ball (0:Plane) r
local notation "μ" => volume.restrict (ball (0:Plane) r)

private theorem band_flux_ibp {L R : Fin 2 → Plane → ℝ}
    (hp : 1 ≤ q) (hw : ∀ i, nhWeakDisk r q (b i) (L i) (R i))
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) (hsu : tsupport ψ ⊆ U) :
    IntegrableOn (fun x => ∑ i, D ψ x (b i) * L i x) U ∧
    (∫ x in U, ψ x * ∑ i, R i x) = -(∫ x in U, ∑ i, D ψ x (b i) * L i x) := by
  have hR (i) : IntegrableOn (fun x => ψ x * R i x) U :=
    jo_disk_integrable hp (hw i).2.1 hψ.continuous.continuousOn
  have hL (i) : IntegrableOn (fun x => D ψ x (b i) * L i x) U :=
    jo_disk_integrable (h := fun x => D ψ x (b i)) hp (jo_disk_memLp (hw i).1 q)
      (((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn)
  simp only [Fin.sum_univ_two, mul_add]
  refine ⟨(hL 0).add (hL 1),?_⟩
  rw [integral_add (hR 0) (hR 1), integral_add (hL 0) (hL 1),
    (hw 0).2.2 _ hψ hs hsu, (hw 1).2.2 _ hψ hs hsu, neg_add]

theorem band_frame_flux_disk (hc : ∀ x ∈ K, ContDiffAt ℝ 2 X x)
    (hi : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, Function.Injective (D X y))
    (hN : ∀ x ∈ K, ContDiffAt ℝ 1 N x) (hn : ∀ x ∈ K, ‖N x‖ = 1)
    (ht : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∀ i, ⟪N y,D X y (b i)⟫ = 0)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    (hh : ∀ x ∈ K, ∀ (z : E3) (t : ℝ), F (X x) (t • z) = |t| * F (X x) z)
    (hq : ∀ x ∈ K, ∀ v, Q (D X x v) = v)
    (hE : ∀ j, ∀ x ∈ K, ContDiffAt ℝ 1 (E j) x)
    (he : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, Orthonormal ℝ (fun i => E i y))
    (hT : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∀ i, ⟪N y,E i y⟫ = 0)
    {p : Fin 2 → Plane → ℝ} {dp : Plane → Fin 2 → Fin 2 → ℝ}
    (hp : 1 ≤ q) (hw : ∀ j i, nhWeakDisk r q (b i) (p j) (fun x => dp x i j)) :
    let g := fun x => ∑ j, p j x • E j x
    let B := fun x => nhHessianColumn Q E x (fun j => p j x) (dp x)
    let J := fun x => joDiv F (X x,N x) (fun j => E j x)
      (fun j => D N x (Q (E j x))) (g x) (B x)
    MemLp (fun x => joArea X x * J x) q μ ∧
    ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      IntegrableOn (fun x => joArea X x * joP F (X x,N x) (svGrad X ψ x) (g x)) U ∧
      (∫ x in U, ψ x * (joArea X x * J x)) =
        -(∫ x in U, joArea X x * joP F (X x,N x) (svGrad X ψ x) (g x)) := by
  intro g B J
  let A := fun j i => bandFrameFlux F X N (E j) i
  let L := fun i x => ∑ j, A j i x * p j x
  let R := fun i x => ∑ j, (A j i x * dp x i j + D (A j i) x (b i) * p j x)
  have ha (j i) (x) (hx : x ∈ K) : ContDiffAt ℝ 1 (A j i) x :=
    band_frame_flux_smooth (hc x hx) (hi x hx).self_of_nhds (hN x hx) (hn x hx)
      (ht x hx).self_of_nhds (hg x hx) (hE j x hx) i
  have h (i) : nhWeakDisk r q (b i) (L i) (R i) := by
    simp only [L, R, Fin.sum_univ_two]
    exact nh_weak_disk_add hp (nh_weak_disk_mul hp (hw 0 i) (ha 0 i))
      (nh_weak_disk_mul hp (hw 1 i) (ha 1 i))
  have hr (x) (hx : x ∈ K) : (∑ i, R i x) = joArea X x * J x :=
    band_frame_flux_trace (hc x hx) (hi x hx) (hN x hx) (hn x hx) (ht x hx)
      (hg x hx) (hh x hx) (hq x hx) (fun j => hE j x hx) (he x hx) (hT x hx)
      (fun j => p j x) (dp x)
  constructor
  · have hm : MemLp (fun x => ∑ i, R i x) q μ := by
      simp only [Fin.sum_univ_two]
      exact (h 0).2.1.add (h 1).2.1
    refine MemLp.ae_eq ?_ hm
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using hr x (ball_subset_closedBall hx)
  · intro ψ hψ hs hsu
    have hl : (fun x => joArea X x * joP F (X x,N x) (svGrad X ψ x) (g x)) =
        fun x => ∑ i, D ψ x (b i) * L i x := by
      funext x
      simp only [g, L, A, bandFrameFlux, svGrad, map_add, map_smul, smul_apply, add_apply,
        smul_eq_mul, Fin.sum_univ_two]
      ring
    rw [hl]
    obtain ⟨hl',heq⟩ := band_flux_ibp hp h hψ hs hsu
    refine ⟨hl', Eq.trans ?_ heq⟩
    exact setIntegral_congr_fun measurableSet_ball fun x hx =>
      congrArg (ψ x * ·) (hr x (ball_subset_closedBall hx)).symm

end RemovableSingularityLean.Weights
