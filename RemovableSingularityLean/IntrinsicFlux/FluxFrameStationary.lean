/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxFrameError
public import RemovableSingularityLean.IntrinsicFlux.FluxFrameMeans
public import RemovableSingularityLean.OneSidedCurvature.HigherLocal
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Tactic.NormNum

/-!
# Angular coefficients in every stationary tangent frame

§5. Use the actual vertical Hessian
and normal derivative on a local defining chart. The estimates and
identities hold in every orthonormal tangent frame, with constants
fixed before the surface. The normal need only be chosen locally.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

open Metric FiniteGenus
local notation "U" => ball (0 : E3) 1

theorem flux_frame_stationary {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {S : Set E3} {x : E3} {g : E3 → ℝ} {e : Fin 2 → E3},
      embedded_surface S → massStationary F S → x ∈ S → x ∈ closedBall (0 : E3) (1/2) →
      defines_surface_at 2 g S x → Orthonormal ℝ e → (∀ i, ⟪gapLocalNormal g x,e i⟫ = 0) →
      let n := gapLocalNormal g x
      let P := frameHessian (F x) n e
      let A := higherAmbientShape (gapLocalNormal g) x e
      let ρ := Real.sqrt P.det
      P.IsSymm ∧ frameElliptic l L P ∧ A.IsSymm ∧ (P * A).trace = -mixedNormalTrace F x n ∧
      (∀ i, P i 0 - (P 0 1 / P 1 1) * P i 1 = if i = 0 then P.det / P 1 1 else 0) ∧
      (∀ i, |(fluxMZero P * A) i 0 - (fluxJP P * A) i 1 / ρ| ≤ L ^ 2 / l ^ 2) ∧
      (∀ t, let E := Real.cos t • e 0 + Real.sin t • e 1
            let V := (-Real.sin t) • e 0 + Real.cos t • e 1
            let H := fderiv ℝ (fderiv ℝ (F x)) n
            l ≤ P.det / H V V ∧ P.det / H V V ≤ L ∧
            HasDerivAt (fluxPhase P) (ρ / H V V - 1) t ∧
            HasDerivAt (fluxLogRatio P) (-H E V / H V V) t) ∧
      (∫ t in (0 : ℝ)..2*π, P.det / fluxRotD P t) = 2*π*ρ ∧
      ∀ i j, (∫ t in (0 : ℝ)..2*π, fluxRotM P t i j) = 2*π*(1 : Mat) i j := by
  obtain ⟨L,hL,hsize,_⟩ := white_coefficient_bounds hf
  refine ⟨L,hL,?_⟩
  intro S x g e hs hstat hx hx' hg he ht n P A ρ
  obtain ⟨φ,b,h,hb',hν,hν',_,ht',ha⟩ := higher_ambient_frame hx hg he ht
  have hxU : x ∈ U := closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1) hx'
  have hn : ‖n‖ = 1 := h.1
  obtain ⟨hP,hH⟩ := hsize (x,n)
    ⟨hx',mem_closedBall_zero_iff.mpr (hn.le.trans (by norm_num)),hn.ge⟩
  obtain ⟨hp,hell'⟩ := higher_frame_elliptic (hf x hxU n (norm_ne_zero_iff.mp
    (hn.trans_ne one_ne_zero))) (hell x hxU n hn) hP he ht
  have hd := hν'.differentiableAt one_ne_zero
  have hA : A.IsSymm := by
    have h' := higher_normal_symm h hν hd ht' b
    rw [ha] at h'
    exact h'
  obtain ⟨W,ho,hxW,hw⟩ := hstat x ⟨hx,hxU⟩
  have htr := stationary_trace_of_moving_normal_on hl hb hh
    (fun y hy z hz => (hf y hy z hz).of_le (by decide)) hs ho hw hxW h hxU hν hd ht' b
  rw [hb',ha] at htr
  have hv : l ≤ P 1 1 := by simpa [frameQuadratic] using (hell' 0 1).1
  refine ⟨hp,hell',hA,htr,flux_frame_radial hp (hl.trans_le hv),
    flux_frame_error hl hp hA hell' htr hH,?_,(flux_frame_means hl hp hell').2⟩
  intro t E V H
  obtain ⟨hd',hb''⟩ := flux_rotate_hessian hp t
  change H V V = fluxRotD P t at hd'
  change H E V = fluxRotB P t at hb''
  rw [hd',hb'']
  exact (flux_phase_derivatives hl hp hell' t).2.2.2

end RemovableSingularityLean.IntrinsicFlux
