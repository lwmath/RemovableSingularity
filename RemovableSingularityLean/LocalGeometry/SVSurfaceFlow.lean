/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVSurfaceIBP
public import RemovableSingularityLean.LocalGeometry.SVWindow
public import RemovableSingularityLean.LocalGeometry.SVCover

/-!
# Jacobi second variation on an oriented surface window

§2. The normal need only be continuous on the surface
inside the window. Extend it measurably for the cofactor formula.
The identity is for the actual localized energy germ, in surface
measure, with no restriction to a single coordinate disk.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

open MeasureTheory
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {M S W : Set E3} {N : E3 → E3} {X : Plane → E3} {F : E3 → E3 → ℝ}
variable {A : E3 → E3 →L[ℝ] E3} {f : E3 → Fin 2 → E3}
variable {x : Plane} {y : E3} {u : E3 → ℝ}
variable {l L : ℝ} {Y : E3 → E3}
local notation "Ω" => ball (0 : E3) 1
local notation "μ" => surfaceMeasure E3
local notation "M₀" => (S ⊓ W)
local notation "a" => svShape M₀ N
local notation "q" => (fun y => joQ F (y,N y) (f y) (fun i => a y (f y i)))
local notation "σ" => (fun y => ∑ i, ‖a y (f y i)‖ ^ 2)
local notation "Q₀" => (fun y => svQuadratic F M₀ N f (y,svJet M₀ N u y))
open scoped Manifold

theorem sv_window_measure
    (hl : 0 < l) (hb : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hstat : stationary F S (Ω \ {0}))
    (ho : IsOpen W) (hkW : IsCompact (closure W)) (hw : closure W ⊆ Ω \ {0}) :
    MeasurableSet M₀ ∧ μ M₀ < ⊤ := by
  obtain ⟨_, hm, _⟩ := variation_test.exists_has_energy hstat ho hkW hw
  have h := punctured_area_lt_top_of_stationary hl hb hstat (closure W) hkW hw
  rw [Measure.restrict_apply hkW.measurableSet, inter_comm] at h
  exact ⟨hm, lt_of_le_of_lt (measure_mono
    (inter_subset_inter (Subset.refl S) (subset_closure (s := W)))) h⟩

private theorem sv_measurable_orientation (hs : embedded_surface S) (hm : MeasurableSet M₀)
    (hN : ContinuousOn N M₀) (hn : ∀ y ∈ M₀, euclideanUnitNormal S y (N y)) :
    ∃ ν : E3 → E3, Measurable ν ∧ (∀ y ∈ S, euclideanUnitNormal S y (ν y)) ∧ EqOn ν N M₀ := by
  classical
  obtain ⟨m, hm', _, hv⟩ := exists_measurable_unit_normal hs
  let ν := (S ∩ W).piecewise ((S ∩ W).piecewise N (fun _ => 0)) m
  have he : EqOn ν N M₀ := by
    intro y hy
    simp only [ν, piecewise_eq_of_mem _ _ _ hy]
  refine ⟨ν, (hN.measurable_piecewise (g := fun _ => 0) continuousOn_const hm).piecewise
    hm hm', ?_, he⟩
  intro y hy
  by_cases h : y ∈ M₀
  · rw [he h]
    exact hn _ h
  · rw [show ν y = m y from piecewise_eq_of_notMem _ _ _ h]
    exact hv _ hy

/-- The second derivative of every measured flow with this normal
speed is the weak Jacobi pairing, with the negative operator sign. -/
theorem sv_surface_flow
    (hl : 0 < l) (hb : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hg : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hs : embedded_surface S) (hstat : stationary F S (Ω \ {0}))
    (ho : IsOpen W) (hkW : IsCompact (closure W)) (hw : closure W ⊆ Ω \ {0})
    (hN : ContinuousOn N (S ∩ W)) (hn : ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y))
    (hdata : ∀ y ∈ M₀, ‖N y‖ = 1 ∧
      (∀ v w, ⟪a y v,w⟫ = ⟪v,a y w⟫) ∧ a y (N y) = 0 ∧
      Orthonormal ℝ (f y) ∧ (∀ i, ⟪N y,f y i⟫ = 0) ∧
      joCurvature F (y,N y) (f y) (fun i => a y (f y i)) = 0)
    (hu : ContDiff ℝ 1 u) (hY : ContDiff ℝ 1 Y) (hsub : tsupport Y ⊆ W)
    (he : ∀ y ∈ M₀, Y y = u y • N y)
    {k : Set E3} (hk : IsCompact k) (hkm : k ⊆ M₀) (hku : ∀ y ∈ M₀, u y ≠ 0 → y ∈ k)
    {δ : ℝ} {Φ : ℝ → E3 → E3} {E : ℝ → ℝ}
    (hδ : 0 < δ) (h₀ : Φ 0 = id)
    (hΦ : ∀ y, IsMIntegralCurveOn (I := 𝓘(ℝ, E3)) (fun t => Φ t y) Y (Ioo (-δ) δ))
    (hE : ∀ t ∈ Ioo (-δ) δ, has_energy (N := E3) F (Φ t '' S) W (E t)) :
    ∃ d : ℝ → ℝ, (∀ᶠ t in 𝓝 0, HasDerivAt E (d t) t) ∧
      HasDerivAt d (∫ y in M₀, Q₀ y ∂μ) 0 := by
  obtain ⟨hm,hμ⟩ := sv_window_measure hl hb hstat ho hkW hw
  obtain ⟨ν,hν,hv,hν'⟩ := sv_measurable_orientation hs hm hN hn
  obtain ⟨hi,d,hd,hd'⟩ := sv_window_secondVariation hl hb hh
    (fun y hy z hz => (hg y hy z hz).of_le (by decide)) hs hstat hν hv ho hkW hw
    hY hsub hδ h₀ hΦ hE
  have heq : EqOn (fun y => secondVariationDensity F Y y (ν y))
      (fun y => secondVariationDensity F Y y (N y)) M₀ := by
    intro y hy
    simp only [hν' hy]
  have hpos (y) (hy : y ∈ M₀) : y ∈ Ω := (hw (subset_closure hy.2)).1
  have hi' := hi.congr_fun heq hm
  have h := sv_surface_ibp hm (fun y hy => hg _ (hpos y hy) _
      (norm_ne_zero_iff.mp ((hn y hy).1.trans_ne one_ne_zero)))
    (fun y hy => (isOpen_ball.eventually_mem (hpos y hy)).mono fun _ hz => hh _ hz)
    hdata hu hY he (sv_cover hs ho hN hn) hN hμ hk hkm hku hi'
  rw [setIntegral_congr_fun hm heq, h] at hd'
  exact ⟨d,hd,hd'⟩

theorem sv_surface_nonneg
    (hl : 0 < l) (hb : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hg : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hs : embedded_surface S) (hstat : stationary F S (Ω \ {0}))
    (ho : IsOpen W) (hkW : IsCompact (closure W)) (hw : closure W ⊆ Ω \ {0})
    (hN : ContinuousOn N (S ∩ W)) (hn : ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y))
    (hdata : ∀ y ∈ M₀, ‖N y‖ = 1 ∧
      (∀ v w, ⟪a y v,w⟫ = ⟪v,a y w⟫) ∧ a y (N y) = 0 ∧
      Orthonormal ℝ (f y) ∧ (∀ i, ⟪N y,f y i⟫ = 0) ∧
      joCurvature F (y,N y) (f y) (fun i => a y (f y i)) = 0)
    (hstable : stable F S (Ω \ {0}))
    (hu : ContDiff ℝ 1 u) (hY : ContDiff ℝ 1 Y) (hsub : tsupport Y ⊆ W)
    (he : ∀ y ∈ M₀, Y y = u y • N y)
    {k : Set E3} (hk : IsCompact k) (hkm : k ⊆ M₀) (hku : ∀ y ∈ M₀, u y ≠ 0 → y ∈ k) :
    0 ≤ ∫ y in M₀, Q₀ y ∂μ := by
  obtain ⟨δ, Φ, E, hδ, h₀, hΦ, hE, d, b', ha, hd, hd'⟩ :=
    hstable Y (contMDiff_vectorSpace_iff_contDiff.mpr hY) W ho hkW hw hsub
  obtain ⟨D', hD, hD'⟩ := sv_surface_flow hl hb hh hg hs hstat ho hkW hw hN hn
    hdata hu hY hsub he hk hkm hku hδ h₀ hΦ hE
  have heq : D' =ᶠ[𝓝 0] d := by
    filter_upwards [hd, hD] with _ ht ht' using ht'.unique ht
  rwa [hD'.unique (hd'.congr_of_eventuallyEq heq)]

end RemovableSingularityLean.LocalGeometry
