/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOImmersion
public import RemovableSingularityLean.LocalGeometry.JOLinear
public import RemovableSingularityLean.LocalGeometry.JOPotential
import Mathlib.Tactic.Linarith

/-!
# Stationarity, Jacobi equation and simultaneous coefficient bounds

§2. All contractions below use the same differential
of the unit normal on the given surface patch. The constants depend
only on the joint unit-normal bounds and tangential ellipticity.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

open FiniteGenus
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₂" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {X N : Plane → E3} {p : Plane} {n : E3}
variable {S : Set E3} {φ : Plane → E3}
local notation "Ω" => ball (0 : E3) 1
variable {F : E3 → E3 → ℝ} {l : ℝ}

/-- At every point of the immersed patch, take any orthonormal tangent
frame. The same shape operator gives the stationary equation, negative
linearization and the estimates on all three coefficients. -/
theorem jo_stationary_jacobi {L : ℝ}
    (hl : 0 < l) (hb : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hg : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hs : embedded_surface S) (hstat : stationary F S (Ω \ {0}))
    (h₂ : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ‖D (D (Function.uncurry F)) (y,n)‖ ≤ L)
    (h₃ : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (y,n)‖ ≤ L)
    (hell : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ v, ⟪n, v⟫ = 0 →
      l * ‖v‖ ^ 2 ≤ D (D (F y)) n v v)
    (hpos : X p ∈ Ω) (hx : ∀ᶠ y in 𝓝 p, X y ∈ S)
    (hc : ContDiffAt ℝ 2 X p) (hi : Function.Injective (D X p))
    (hN : DifferentiableAt ℝ N p) (hn : ∀ᶠ y in 𝓝 p, ‖N y‖ = 1)
    (ht : ∀ᶠ y in 𝓝 p, ∀ v, ⟪N y, D X y v⟫ = 0) :
    let x := X p
    let n := N p
    ∃ T : E3 →L[ℝ] E3, (∀ i, T (D X p (b₂ i)) = D N p (b₂ i)) ∧
      (∀ v w, ⟪T v, w⟫ = ⟪v, T w⟫) ∧ T n = 0 ∧
      ∀ e : Fin 2 → E3, Orthonormal ℝ e → (∀ i, ⟪n, e i⟫ = 0) →
      let A := fun i => T (e i)
      let S₂ := ∑ i, ‖A i‖ ^ 2
      joCurvature F (x,n) e A = 0 ∧
      (∀ v, ⟪n, v⟫ = 0 → l * ‖v‖ ^ 2 ≤ joP F (x,n) v v ∧ joP F (x,n) v v ≤ L * ‖v‖ ^ 2) ∧
      |joH F (x,n)| ≤ 3 * L ∧
      (∀ w, |∑ i, D (joP F) (x,n) (e i, A i) (e i) w| ≤
        L * (2 + ∑ i, ‖A i‖) * ‖w‖) ∧
      (∀ a, |joR F (x,n) e A a| ≤ L * ‖a‖ * ((∑ i, ‖A i‖) + 3)) ∧
      l / 2 * S₂ - (L ^ 2 / l + 3 * L) ≤ joQ F (x,n) e A ∧
      joQ F (x,n) e A ≤ 4 * L * (1 + S₂) ∧
      ∀ (u : ℝ) (g : E3) (B : Fin 2 → E3), ⟪n, g⟫ = 0 → (∀ i, ⟪n, B i⟫ = 0) →
        HasDerivAt (fun t => joCurvature F (x + t • (u • n), joMotionN n g t)
          (joMotionE n e g t) (joMotionS n e A g B u t)) (-joJacobi F (x,n) e A u g B) 0 := by
  intro x n
  obtain ⟨T, hd, hsym, hz, htr⟩ :=
    jo_patch_shape hl hb hh hg hs hstat hpos hx hc hi hN hn ht
  refine ⟨T, hd, hsym, hz, ?_⟩
  intro e he het A S₂
  have hn' : ‖n‖ = 1 := hn.self_of_nhds
  have hC := hg x hpos n (norm_ne_zero_iff.mp (hn'.trans_ne one_ne_zero))
  have hD := h₂ x hpos n hn'
  have hE := h₃ x hpos n hn'
  have hL : 0 ≤ L := (norm_nonneg _).trans hD
  have ha (i) : ⟪n, A i⟫ = 0 := by
    change ⟪N p, T (e i)⟫ = 0
    rw [← hsym, hz, inner_zero_left]
  have hA (i j) : ⟪A i, e j⟫ = ⟪A j, e i⟫ :=
    (hsym _ _).trans (real_inner_comm _ _)
  obtain ⟨hlo, hup⟩ := joQ_bounds hC hD hE hl (hell x hpos n hn') hn' he ha
  refine ⟨htr e he het, ?_, joH_bound hC hD, jo_drift_bound hC hE hL he A,
    joR_bound hC hE he A, hlo, hup, ?_⟩
  · intro v hv
    refine ⟨hell x hpos n hn' v hv, (le_abs_self _).trans ?_⟩
    rw [sq, ← mul_assoc]
    exact joP_bound hC hD v v
  · intro u g B hgn hB
    exact jo_linearization hC ((isOpen_ball.eventually_mem hpos).mono fun _ hy => hh _ hy)
      hn' he het ha hA hgn u B hB

end RemovableSingularityLean.LocalGeometry
