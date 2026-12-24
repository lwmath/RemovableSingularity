/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFluxChart
import RemovableSingularityLean.OneSidedCurvature.HigherConnectionOverlap
import RemovableSingularityLean.OneSidedCurvature.HigherFluxOverlap

/-!
# Agreement of the ambient representatives at a common point

§4. Extend the two coordinate product identities to a
directional identity, then use the connection transformation to compare
the covariant derivatives on the first frame. The common value of V
comes from the scalar defined on the surface.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature.HigherFluxChart

open Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {F : E3 → E3 → ℝ} {S : Set E3} {A B : HigherFluxChart F S}
    {p q : Plane} {Φ : Plane → Plane} {P : Plane → Mat} {ε : ℝ}

private theorem overlap_direction {L : Plane →L[ℝ] Plane} {T : Mat} {d₁ d₂ : Fin 2 → Mat}
    (hdt : ∀ k, let dP := Matrix.of fun i j => D (fun z => P z i j) p (e k)
      (∑ l, (L (e k)) l • d₂ l) = ε •
        (dP * T * (P p).transpose + P p * d₁ k * (P p).transpose + P p * T * dP.transpose))
    (v : Plane) :
    let dP := Matrix.of fun i j => D (fun z => P z i j) p v
    (∑ l, (e).repr (L v) l • d₂ l) = ε •
      (dP * T * (P p).transpose + P p * (∑ k, (e).repr v k • d₁ k) * (P p).transpose +
        P p * T * dP.transpose) := by
  let dP := fun w => Matrix.of fun i j => D (fun z => P z i j) p w
  have hl (l) : (∑ k, (e).repr v k * (L (e k)) l) = L v l := by
    let f := (EuclideanSpace.proj l : Plane →L[ℝ] ℝ).comp L
    change (∑ k, (e).repr v k • f (e k)) = f v
    simp_rw [← map_smul, ← map_sum, (e).sum_repr]
  have hL : (∑ l, (e).repr (L v) l • d₂ l) =
      ∑ k, (e).repr v k • ∑ l, (L (e k)) l • d₂ l := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, hl]
    rfl
  have hP : dP v = ∑ k, (e).repr v k • dP (e k) := by
    ext i j
    simp only [dP, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
      ← map_smul, ← map_sum, (e).sum_repr]
  have hPt : (dP v).transpose = ∑ k, (e).repr v k • (dP (e k)).transpose := by
    ext i j
    simp only [dP, Matrix.sum_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply,
      ← map_smul, ← map_sum, (e).sum_repr]
  change _ = ε • (dP v * T * (P p).transpose +
    P p * (∑ k, (e).repr v k • d₁ k) * (P p).transpose + P p * T * (dP v).transpose)
  rw [hL, hPt, hP]
  simp_rw [hdt, smul_comm _ ε]
  rw [← Finset.smul_sum]
  simp only [dP, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_add,
    Finset.sum_add_distrib]

private theorem frame_near (hp : p ∈ ball 0 A.r) :
    ∀ᶠ z in 𝓝 p, Orthonormal ℝ (fun i => A.E i z) := by
  filter_upwards [isOpen_ball.eventually_mem hp] with z hz
  obtain ⟨_,_,_,_,_,_,_,_,ho,_⟩ := A.graph z (ball_subset_ball A.hrR.le hz)
  exact ho

/-- Coordinate product identities for the centered tensor suffice to
identify both ambient representatives at a common point. -/
theorem point_overlap (hp : p ∈ ball 0 A.r) (hq : q ∈ ball 0 B.r)
    (he : A.X p = B.X q) (hε : ε = 1 ∨ ε = -1)
    (hdΦ : D Φ p = B.Q.comp (D A.X p)) (hP : (P p).transpose * P p = 1)
    (hexp : ∀ i, B.E i q = ∑ j, P p i j • A.E j p)
    (hconn : ∀ v, (Matrix.of fun i j => D (fun z => P z i j) p v) =
      higherConnection B.E q (D Φ p v) * P p - P p * higherConnection A.E p v)
    (ht : B.T q = ε • (P p * A.T p * (P p).transpose))
    (hdt : ∀ k, let dP := Matrix.of fun i j => D (fun z => P z i j) p (e k)
      (∑ l, (D Φ p (e k)) l • B.dT q l) = ε • (dP * A.T p * (P p).transpose +
        P p * A.dT p k * (P p).transpose + P p * A.T p * dP.transpose))
    (ha : ∀ k, A.dT p k = !![A.dT p k 0 0, A.dT p k 0 1; A.dT p k 0 1, -A.dT p k 0 0])
    (hb : ∀ k, B.dT q k = !![B.dT q k 0 0, B.dT q k 0 1; B.dT q k 0 1, -B.dT q k 0 0]) :
    A.L (A.X p) = B.L (B.X q) ∧ A.Y (A.X p) = B.Y (B.X q) := by
  obtain ⟨_,_,_,_,_,hQa,_,hd₁,_,_,ht₁,hv₁,hba⟩ := A.graph p (ball_subset_ball A.hrR.le hp)
  obtain ⟨_,_,_,_,_,hQb,_,hd₂,_,_,ht₂,hv₂,_⟩ := B.graph q (ball_subset_ball B.hrR.le hq)
  have hcov (i) : higherCovariant (B.T q) (B.dT q) B.E q (B.Q (A.E i p)) =
      ε • (P p * higherCovariant (A.T p) (A.dT p) A.E p (A.Q (A.E i p)) * (P p).transpose) := by
    have h := higher_covariant_overlap (dt₁ := A.dT p) (dt₂ := B.dT q)
      (hconn (A.Q (A.E i p))) ht (overlap_direction hdt _)
    rwa [hdΦ, ContinuousLinearMap.comp_apply, hba] at h
  have hs : ε * ε = 1 := by rcases hε with rfl | rfl <;> simp
  have h := higher_flux_overlap (higherV (A.T p)) hP hs hexp
    (fun i => (hd₁ i).differentiableAt one_ne_zero) (frame_near hp)
    (fun i => (hd₂ i).differentiableAt one_ne_zero) (frame_near hq)
    ht₁ ha ht₂ hb ht hcov
  have hv : higherV (B.T q) = higherV (A.T p) := by rw [hv₁, hv₂, he]
  simp only [L, Y, hQa, hQb, hv]
  exact ⟨h.1.symm, h.2.symm⟩

/-- For the matrix of inner products the connection identity follows
from the chart and frame data. -/
theorem point_overlap_frame (hp : p ∈ ball 0 A.r) (hq : q ∈ ball 0 B.r)
    (he : A.X p = B.X q) (hε : ε = 1 ∨ ε = -1)
    (hΦ : ContDiffAt ℝ 1 Φ p) (hΦp : Φ p = q) (hdΦ : D Φ p = B.Q.comp (D A.X p))
    (hcross : ∀ᶠ z in 𝓝 p, P z = Matrix.of fun i j => ⟪B.E i (Φ z), A.E j z⟫)
    (hP : (P p).transpose * P p = 1)
    (hexp : ∀ i, B.E i q = ∑ j, P p i j • A.E j p)
    (ht : B.T q = ε • (P p * A.T p * (P p).transpose))
    (hdt : ∀ k, let dP := Matrix.of fun i j => D (fun z => P z i j) p (e k)
      (∑ l, (D Φ p (e k)) l • B.dT q l) = ε • (dP * A.T p * (P p).transpose +
        P p * A.dT p k * (P p).transpose + P p * A.T p * dP.transpose))
    (ha : ∀ k, A.dT p k = !![A.dT p k 0 0, A.dT p k 0 1; A.dT p k 0 1, -A.dT p k 0 0])
    (hb : ∀ k, B.dT q k = !![B.dT q k 0 0, B.dT q k 0 1; B.dT q k 0 1, -B.dT q k 0 0]) :
    A.L (A.X p) = B.L (B.X q) ∧ A.Y (A.X p) = B.Y (B.X q) := by
  refine point_overlap hp hq he hε hdΦ hP hexp ?_ ht hdt ha hb
  intro v
  subst q
  obtain ⟨_,_,_,_,_,_,_,hd₁,_⟩ := A.graph p (ball_subset_ball A.hrR.le hp)
  obtain ⟨_,_,_,_,_,_,_,hd₂,_⟩ := B.graph (Φ p) (ball_subset_ball B.hrR.le hq)
  let R := fun z => Matrix.of fun i j => ⟪B.E i (Φ z), A.E j z⟫
  have hR : P p = R p := hcross.self_of_nhds
  have hd (i j) : D (fun z => P z i j) p = D (fun z => R z i j) p := by
    have hh : (fun z => P z i j) =ᶠ[𝓝 p] fun z => R z i j :=
      hcross.mono fun _ hz => congrArg (fun M : Mat => M i j) hz
    exact hh.fderiv_eq
  rw [hR] at hP hexp ⊢
  simp_rw [hd]
  exact higher_connection_overlap hΦ hd₁ hd₂ (frame_near hp) v hP hexp

end RemovableSingularityLean.OneSidedCurvature.HigherFluxChart
