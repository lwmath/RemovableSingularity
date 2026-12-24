/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.MovingNormal
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

/-!
# Negative determinant at a regular stationary contact

§3. At a contact both the surface and the leaf satisfy
the same stationarity equation. The chart form of the surface
equation uses the derivative of its varying unit normal.
-/

public section

open Set Filter Topology NormedSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

open RemovalCriteria

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℝ

private theorem positive_frame {P : Mat₂} {m M : ℝ} (hm : 0 < m)
    (hP : frameElliptic m M P) (hs : P 1 0 = P 0 1) :
    0 < P 0 0 ∧ 0 < P 1 1 ∧ 0 < P.det := by
  have hp := (hP 1 0).1
  have hq := (hP 0 1).1
  simp only [frameQuadratic, one_pow, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_one,
    add_zero, zero_add] at hp hq
  have hpos := hm.trans_le hp
  refine ⟨hpos, hm.trans_le hq, pos_of_mul_pos_right ?_ hpos.le⟩
  have hh := (hP (-P 0 1) (P 0 0)).1
  have hv := mul_pos hm (add_pos_of_nonneg_of_pos (sq_nonneg (-P 0 1)) (sq_pos_of_pos hpos))
  refine (hv.trans_le hh).trans_eq ?_
  rw [frameQuadratic, Matrix.det_fin_two, hs]
  ring

variable {S : Set E3} {x n : E3} {φ ν : Plane → E3}
  {G : E3 → E3 → ℝ} {D : E3 → ℝ}

/-- Use a single orthonormal basis for the normal derivative, the
stationary equation, the leaf Hessian and the determinant test. -/
theorem normal_chart.stationary_contact (h : normal_chart S x n φ)
    (hν : ν 0 = n) (hd : DifferentiableAt ℝ ν 0)
    (ht : ∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y, fderiv ℝ φ y v⟫ = 0)
    (b : OrthonormalBasis (Fin 2) ℝ Plane)
    (hh : ∀ (z : E3) (t : ℝ), G x (t • z) = |t| * G x z)
    (hc : ContDiffAt ℝ 2 (G x) n) (hD : ContDiffAt ℝ 2 D x)
    (hstat : (frameHessian (G x) n (fderiv ℝ φ 0 ∘ b) *
      Matrix.of fun i j => ⟪fderiv ℝ ν 0 (b i), fderiv ℝ φ 0 (b j)⟫).trace =
        -mixedNormalTrace G x n)
    (hleaf : leafOperator G D x n = 0) :
    (frameHessian (G x) n (fderiv ℝ φ 0 ∘ b) *
      Matrix.of fun i j => fderiv ℝ (fderiv ℝ (D ∘ φ)) 0 (b i) (b j)).trace = 0 := by
  let e := fderiv ℝ φ 0 ∘ b
  let A := Matrix.of fun i j => ⟪fderiv ℝ ν 0 (b i), fderiv ℝ φ 0 (b j)⟫
  have ha (i j) : fderiv ℝ (fderiv ℝ φ) 0 (b i) (b j) = (-A i j) • n :=
    h.shape_identity hν hd ht _ _
  obtain ⟨hn, h0, hφ, _, _, ⟨i, hi, he⟩, _⟩ := h
  have heq : e = i ∘ b := funext fun j => hi _
  have ho : Orthonormal ℝ e := heq.symm ▸ b.orthonormal.comp_linearIsometry i
  have hperp (j) : ⟪n, e j⟫ = 0 := (he _).mpr ⟨b j, (hi _).symm⟩
  have hess : (Matrix.of fun i j => fderiv ℝ (fderiv ℝ (D ∘ φ)) 0 (b i) (b j)) =
      surfaceFrameHessian D x e n A := by
    ext j k
    exact hessian_comp_eq_surfaceFrameHessian b hφ h0 hD (fun _ => rfl) ha j k
  rw [hess]
  exact (leafOperator_eq_trace ho hn hperp hh hc hstat D).symm.trans hleaf

/-- The nondegenerate saddle at a regular preimage. F is the local
direction map in a sphere chart. The ambient stationarity equations
replace any hypothesis on the Hessian of the restricted leaf. -/
theorem regular_stationary_saddle {p : E3} {R m M : ℝ} {u : E3 → ℝ}
    {N : Plane × Plane → E3} {F : Plane → Plane} {ℓ : ℝ → E3 → ℝ}
    (hs : embedded_surface S) (hx : x ∈ surface_critical S p R u)
    (hu : DifferentiableAt ℝ u x) (h : normal_chart S x n φ)
    (hν : ν 0 = n) (hd : DifferentiableAt ℝ ν 0)
    (hunit : ∀ᶠ y in 𝓝 0, ‖ν y‖ = 1)
    (ht : ∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y, fderiv ℝ φ y v⟫ = 0)
    (hN : DifferentiableAt ℝ N (0, F 0))
    (h1 : ∀ᶠ q in 𝓝 ((0 : Plane), F 0), ‖N q‖ = 1)
    (hi : Function.Injective (fun w => fderiv ℝ N (0, F 0) (0, w)))
    (hF : DifferentiableAt ℝ F 0) (hr : (fderiv ℝ F 0).det ≠ 0)
    (hbranch : ∀ᶠ y in 𝓝 0, N (y, F y) = ν y)
    (hℓ : ContDiffAt ℝ 2 (ℓ (u x)) x)
    (hg : DifferentiableAt ℝ (fun q : E3 × ℝ => gradient (ℓ q.2) q.1) (x, u x))
    (hne : gradient (ℓ (u x)) x ≠ 0)
    (hdir : ∀ᶠ y in 𝓝 0, N (y, F 0) = normalize (gradient (ℓ (u (φ y))) (φ y)))
    (b : OrthonormalBasis (Fin 2) ℝ Plane)
    (hh : ∀ (z : E3) (t : ℝ), G x (t • z) = |t| * G x z)
    (hc : ContDiffAt ℝ 2 (G x) n)
    (hm : 0 < m) (hP : frameElliptic m M (frameHessian (G x) n (fderiv ℝ φ 0 ∘ b)))
    (hstat : (frameHessian (G x) n (fderiv ℝ φ 0 ∘ b) *
      Matrix.of fun i j => ⟪fderiv ℝ ν 0 (b i), fderiv ℝ φ 0 (b j)⟫).trace =
        -mixedNormalTrace G x n)
    (hleaf : leafOperator G (ℓ (u x)) x n = 0) :
    (Matrix.of fun i j => fderiv ℝ (fderiv ℝ (ℓ (u x) ∘ φ)) 0 (b i) (b j)).det < 0 := by
  have h0 := h.2.1
  have hφ := h.2.2.1
  have hφ' := hφ.differentiableAt (by norm_num)
  let a := u ∘ φ
  have hax : a 0 = u x := congrArg u h0
  have hz : HasFDerivAt a (0 : Plane →L[ℝ] ℝ) 0 := by
    have hu' : DifferentiableAt ℝ u (φ 0) := h0.symm ▸ hu
    have ha := (hu'.comp 0 hφ').hasFDerivAt
    rw [(h.critical_iff hs hx.1 hu).mp hx] at ha
    exact ha
  have hℓ' : ContDiffAt ℝ 2 (ℓ (a 0)) (φ 0) := by rw [hax, h0]; exact hℓ
  have hg' : DifferentiableAt ℝ (fun q : Plane × ℝ => gradient (ℓ q.2) (φ q.1)) (0, a 0) := by
    have hy : DifferentiableAt ℝ (fun q : E3 × ℝ => gradient (ℓ q.2) q.1) (φ 0, a 0) := by
      rw [hax, h0]
      exact hg
    exact hy.comp (0, a 0) (f := fun q : Plane × ℝ => (φ q.1, q.2))
      ((hφ'.comp (0, a 0) (f := Prod.fst) differentiableAt_fst).prodMk differentiableAt_snd)
  have hn : gradient (ℓ (a 0)) (φ 0) ≠ 0 := by rw [hax, h0]; exact hne
  have hH := tangency_hessian hN hd hF h1 hunit hbranch hφ hℓ' hz hg' hn hdir ht
  rw [hax, h0] at hH
  let P := frameHessian (G x) n (fderiv ℝ φ 0 ∘ b)
  have hp : P 1 0 = P 0 1 :=
    hc.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) _ _
  obtain ⟨hp0, hp1, hpdet⟩ := positive_frame hm hP hp
  have hperp : ∀ v, ⟪N (0, F 0), fderiv ℝ φ 0 v⟫ = 0 := by
    rw [hbranch.self_of_nhds]
    exact ht.self_of_nhds
  obtain ⟨i, hi', _⟩ := h.2.2.2.2.2.1
  have hinj : Function.Injective (fderiv ℝ φ 0) :=
    fun v w hvw => i.injective ((hi' v).symm.trans (hvw.trans (hi' w)))
  rw [hax] at hℓ'
  exact regular_tangency_det_neg (by simp [E3]) hN h1 hi hr hperp hinj
    (norm_pos_iff.mpr hne) (hℓ'.comp 0 hφ) hH b.toBasis P hp0 hp1 hpdet hp
    (h.stationary_contact hν hd ht b hh hc hℓ hstat hleaf)

end RemovableSingularityLean.FiniteGenus
