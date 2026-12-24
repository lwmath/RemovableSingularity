/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVIdentity
public import RemovableSingularityLean.LocalGeometry.SVNormal
public import RemovableSingularityLean.LocalGeometry.SVArea
public import RemovableSingularityLean.LocalGeometry.SVWindow
public import RemovableSingularityLean.LocalGeometry.SVExtend

/-!
# Second derivative of the localized energy of a normal flow

§2. The graph occupies the surface in the open window.
Every C¹ extension of the prescribed compactly supported normal
velocity gives the same second derivative, computed with the area
normalization of the project's surface measure.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

open MeasureTheory
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {x : Plane} {u : Plane → ℝ}
local notation "Z" => (fun y => (X y, N y))
local notation "Y₀" => joDual X
local notation "ρ" => joArea X
variable {S W : Set E3} {Q : E3 → Plane} {r l : ℝ} {Y : E3 → E3}
local notation "Ω" => ball (0 : E3) 1
local notation "U" => ball (0 : Plane) r
local notation "K" => closedBall (0 : Plane) r
variable {A : Plane → E3 →L[ℝ] E3} {f : Plane → Fin 2 → E3}

open scoped Manifold

theorem sv_flow
    (hl : 0 < l) (hb : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hg : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hs : embedded_surface S) (hstat : stationary F S (Ω \ {0}))
    (hpos : ∀ x ∈ K, X x ∈ Ω)
    (hc : ∀ x ∈ K, ContDiffAt ℝ 2 X x)
    (hi : ∀ x ∈ K, Function.Injective (D X x))
    (hN : ∀ x ∈ K, ContDiffAt ℝ 1 N x)
    (hn : ∀ x ∈ K, ‖N x‖ = 1)
    (ht : ∀ x ∈ K, ∀ v, ⟪N x, D X x v⟫ = 0)
    (hQ : ContDiff ℝ 1 Q) (hinv : ∀ x ∈ K, Q (X x) = x)
    (ho : IsOpen W) (hiso : S ∩ W = X '' U)
    (hkW : IsCompact (closure W)) (hw : closure W ⊆ Ω \ {0})
    (hshape : ∀ x ∈ U, (∀ i, A x (D X x (b i)) = D N x (b i)) ∧
      (∀ v w, ⟪A x v, w⟫ = ⟪v, A x w⟫) ∧ A x (N x) = 0 ∧ Orthonormal ℝ (f x) ∧
      (∀ i, ⟪N x, f x i⟫ = 0) ∧ joCurvature F (X x,N x) (f x) (fun i => A x (f x i)) = 0)
    (hu : ContDiff ℝ 1 u) (hk : HasCompactSupport u) (htu : tsupport u ⊆ U)
    (hY : ContDiff ℝ 1 Y) (hsub : tsupport Y ⊆ W)
    (he : ∀ x ∈ U, Y (X x) = u x • N x)
    {δ : ℝ} {Φ : ℝ → E3 → E3} {E : ℝ → ℝ}
    (hδ : 0 < δ) (h₀ : Φ 0 = id)
    (hΦ : ∀ y, IsMIntegralCurveOn (I := 𝓘(ℝ, E3)) (fun t => Φ t y) Y (Ioo (-δ) δ))
    (hE : ∀ t ∈ Ioo (-δ) δ, has_energy (N := E3) F (Φ t '' S) W (E t)) :
    ∃ d : ℝ → ℝ, (∀ᶠ t in 𝓝 0, HasDerivAt E (d t) t) ∧
      HasDerivAt d (svAreaFactor * ∫ x in U, svForm F X N A f u x) 0 := by
  obtain ⟨ν, hν, hv, hva⟩ := sv_normal hs hc hi hN hn ht hQ hinv ho hiso
  obtain ⟨hint, d, hd, hd'⟩ := sv_window_secondVariation hl hb hh
    (fun y hy z hz => (hg y hy z hz).of_le (by decide)) hs hstat hν hv ho hkW hw
    hY hsub hδ h₀ hΦ hE
  have hin : InjOn X K := fun a ha c hc' heq =>
    (hinv a ha).symm.trans ((congrArg Q heq).trans (hinv c hc'))
  rw [hiso] at hint hd'
  obtain ⟨hi', heq⟩ := sv_area hc hi hin hint
  have he' : EqOn (fun x => ρ x * secondVariationDensity F Y (X x) (ν (X x)))
      (fun x => ρ x * secondVariationDensity F Y (X x) (N x)) U := by
    intro x hx
    simp only [hva x hx]
  have hgg x hx := hg _ (hpos x hx) _ (norm_ne_zero_iff.mp ((hn x hx).trans_ne one_ne_zero))
  have hg' := sv_integral hc hi hN hn ht hgg
    (fun x hx => (isOpen_ball.eventually_mem (hpos x (ball_subset_closedBall hx))).mono
      fun _ hy => hh _ hy) hshape hu hk htu hY he (hi'.congr_fun he' measurableSet_ball)
  rw [heq, setIntegral_congr_fun measurableSet_ball he', hg'] at hd'
  exact ⟨d, hd, hd'⟩

/-- Stability is used on the actual C¹ ambient extension of the
normal speed. Uniqueness of both derivatives identifies the sign. -/
theorem sv_nonneg
    (hl : 0 < l) (hb : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hg : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hs : embedded_surface S) (hstat : stationary F S (Ω \ {0}))
    (hpos : ∀ x ∈ K, X x ∈ Ω)
    (hc : ∀ x ∈ K, ContDiffAt ℝ 2 X x)
    (hi : ∀ x ∈ K, Function.Injective (D X x))
    (hN : ∀ x ∈ K, ContDiffAt ℝ 1 N x)
    (hn : ∀ x ∈ K, ‖N x‖ = 1)
    (ht : ∀ x ∈ K, ∀ v, ⟪N x, D X x v⟫ = 0)
    (hQ : ContDiff ℝ 1 Q) (hinv : ∀ x ∈ K, Q (X x) = x)
    (ho : IsOpen W) (hiso : S ∩ W = X '' U)
    (hkW : IsCompact (closure W)) (hw : closure W ⊆ Ω \ {0})
    (hshape : ∀ x ∈ U, (∀ i, A x (D X x (b i)) = D N x (b i)) ∧
      (∀ v w, ⟪A x v, w⟫ = ⟪v, A x w⟫) ∧ A x (N x) = 0 ∧ Orthonormal ℝ (f x) ∧
      (∀ i, ⟪N x, f x i⟫ = 0) ∧ joCurvature F (X x,N x) (f x) (fun i => A x (f x i)) = 0)
    (hstable : stable F S (Ω \ {0}))
    (hu : ContDiff ℝ 1 u) (hk : HasCompactSupport u) (htu : tsupport u ⊆ U) :
    0 ≤ ∫ x in U, svForm F X N A f u x := by
  have hx : X '' U ⊆ W := by rw [← hiso]; exact inter_subset_right
  obtain ⟨Y, hY, hsub, he⟩ := sv_extend hc hN hQ hinv ho hx hu hk htu
  obtain ⟨δ, Φ, E, hδ, h₀, hΦ, hE, d, a, ha, hd, hd'⟩ :=
    hstable Y (contMDiff_vectorSpace_iff_contDiff.mpr hY) W ho hkW hw hsub
  obtain ⟨D', hD, hD'⟩ := sv_flow hl hb hh hg hs hstat hpos hc hi hN hn ht hQ hinv ho hiso hkW hw
    hshape hu hk htu hY hsub (fun x hx => he _ (ball_subset_closedBall hx)) hδ h₀ hΦ hE
  have heq : D' =ᶠ[𝓝 0] d := by
    filter_upwards [hd, hD] with _ ht ht' using ht'.unique ht
  rw [← hD'.unique (hd'.congr_of_eventuallyEq heq)] at ha
  exact nonneg_of_mul_nonneg_right ha svAreaFactor_pos

end RemovableSingularityLean.LocalGeometry
