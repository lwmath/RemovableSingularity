/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxBetaContinuous

/-!
# Continuity of the angular covector in the moving frame

§5. Express the input in the given tangent frame, so
the resulting ambient covector vanishes on the normal. Its continuity
in operator norm follows from the position and normal variations of
the vertical Hessian.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Vec" => Fin 2 → ℝ

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "U" => ball (0 : E3) 1

/-- Angular covector at the first frame vector, extended by zero on the normal. -/
@[expose] noncomputable def fluxLFrame (F : E3 → E3 → ℝ) (p : Data) : E3 →ₗ[ℝ] ℝ :=
  let H := fluxNormalChange F p.1.1 p.1.2 p.2
  (fluxL (fluxFrameP F p) H 0).comp
    (LinearMap.pi fun i => (innerSL ℝ (p.2 i)).toLinearMap)

theorem flux_L_radial (F : E3 → E3 → ℝ) {p : Data} (hp : p ∈ fluxFrames) :
    fluxLFrame F p p.1.2 = 0 := by
  have hz : (fun i => ⟪p.2 i,p.1.2⟫) = (0 : Vec) :=
    funext fun i => (real_inner_comm p.1.2 _).trans (hp.2 i)
  change fluxL (fluxFrameP F p) (fluxNormalChange F p.1.1 p.1.2 p.2) 0
    (fun i => ⟪p.2 i,p.1.2⟫) = 0
  rw [hz,map_zero]

theorem flux_L_continuous {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ContinuousOn (fun p => (fluxLFrame F p).toContinuousLinearMap) fluxFrames := by
  refine continuousOn_clm_apply.mpr fun w p hp => ?_
  obtain ⟨hd,he,_,hP,hC⟩ := flux_frame_variations hl hf hell p hp
  let P := fluxFrameP F
  let H := fun q : Data => fluxNormalChange F q.1.1 q.1.2 q.2
  let y := fun q : Data => fun i => ⟪q.2 i,w⟫
  let z := fun q => (fluxJP (P q)).mulVec (y q)
  have hv (i : Fin 2) : ContinuousAt (fun q : Data => q.2 i) p :=
    ((continuous_apply i).comp continuous_snd).continuousAt
  have hy (i) : ContinuousAt (fun q => y q i) p := (hv i).inner continuousAt_const
  have hz₀ : ContinuousAt (fun q => z q 0) p := by
    simp only [z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ((hP 1 0).neg.mul (hy 0)).add ((hP 1 1).neg.mul (hy 1))
  have hz₁ : ContinuousAt (fun q => z q 1) p := by
    simp only [z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ((hP 0 0).mul (hy 0)).add ((hP 0 1).mul (hy 1))
  have hY (i j) : ContinuousAt (fun q => H q (y q) i j) p :=
    hC (continuousAt_const (y := (0 : E3))) (((hy 0).smul (hv 0)).add ((hy 1).smul (hv 1))) i j
  have hZ (i j) : ContinuousAt (fun q => H q (z q) i j) p :=
    hC (continuousAt_const (y := (0 : E3))) ((hz₀.smul (hv 0)).add (hz₁.smul (hv 1))) i j
  obtain ⟨hr,hy',ha⟩ := flux_coeff_continuous hP hY hd he
  have hz' := (flux_coeff_continuous hP hZ hd he).2.1
  have hb : ContinuousAt (fun q => fluxRotB (P q) 0) p := by
    simp only [fluxRotB, Real.sin_zero, Real.cos_zero, mul_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), one_pow, sub_zero, mul_one, zero_add]
    exact hP 0 1
  have hd' : ContinuousAt (fun q => fluxRotD (P q) 0) p ∧ fluxRotD (P p) 0 ≠ 0 := by
    have h0 (M : Matrix (Fin 2) (Fin 2) ℝ) : fluxRotD M 0 = M 1 1 := by
      simp [fluxRotD,frameQuadratic]
    simp only [h0]
    exact ⟨hP 1 1,he.ne'⟩
  change ContinuousWithinAt (fun q => fluxL (P q) (H q) 0 (y q)) fluxFrames p
  simp only [flux_L_apply]
  exact (ha.sub (((hr.mul hy').sub ((hb.div hr (Real.sqrt_pos.mpr hd).ne').mul hz')).div
    hd'.1 hd'.2)).continuousWithinAt

end RemovableSingularityLean.IntrinsicFlux
