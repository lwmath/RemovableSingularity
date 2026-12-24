/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVCompactWindow
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology

/-!
# Stability of the quadratic form for arbitrary compact support

§2. Select a relatively compact open window only
after choosing the test. The potential is computed in the same
orthonormal frame on the full surface and in the window.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff
open MeasureTheory

variable {S W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}
variable {f : E3 → Fin 2 → E3} {u : E3 → ℝ} {l L : ℝ}
local notation "D" => fderiv ℝ
local notation "Ω" => ball (0 : E3) 1
local notation "U" => (Ω \ {0})
local notation "M₀" => (S ⊓ U)
local notation "μ" => surfaceMeasure E3
local notation "a" => svShape M₀ N

local notation "Q₀" => (fun y => svQuadratic F M₀ N f (y,svJet M₀ N u y))
local notation "B₁" => (fun y => (∑ i, ‖a y (f y i)‖ ^ 2) * u y ^ 2)
local notation "B₂" => (fun y => ‖gapTangentialGradient M₀ (N y) u y‖ ^ 2 + u y ^ 2)

/-- The Jacobi form is nonnegative for each compactly supported Lipschitz
speed on the whole oriented part in the punctured ball. -/
theorem sv_compact_lipschitz
    (hl : 0 < l) (hb : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hg : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hs : embedded_surface S) (hstat : stationary F S U)
    (hN : ContinuousOn N M₀) (hn : ∀ y ∈ M₀, euclideanUnitNormal S y (N y))
    (hstable : stable F S U)
    (hdata : ∀ y ∈ M₀, ‖N y‖ = 1 ∧
      (∀ v w, ⟪a y v,w⟫ = ⟪v,a y w⟫) ∧ a y (N y) = 0 ∧
      Orthonormal ℝ (f y) ∧ (∀ i, ⟪N y,f y i⟫ = 0) ∧
      joCurvature F (y,N y) (f y) (fun i => a y (f y i)) = 0)
    (hu : HasCompactSupport ((S ∩ U).domRestrict u)) (hLip : ∃ C, LipschitzOnWith C u M₀) :
    IntegrableOn Q₀ M₀ μ ∧ 0 ≤ (∫ y in M₀, Q₀ y ∂μ) ∧
    IntegrableOn B₁ M₀ μ ∧ IntegrableOn B₂ M₀ μ := by
  obtain ⟨V,ho,hk,hw,hu',hz⟩ := sv_compact_window N hu
  have hm : MeasurableSet M₀ :=
    (measurableSet_gap_surface hs).inter (isOpen_ball.sdiff isClosed_singleton).measurableSet
  have hsub : S ∩ V ⊆ M₀ := fun y hy => ⟨hy.1,hw (subset_closure hy.2)⟩
  have he (y) (hy : y ∈ V) := sv_compact_local (S := S) N u ho hw hy
  obtain ⟨C,hC⟩ := hLip
  obtain ⟨hQ,hpos,hB,hE⟩ := sv_surface_lipschitz (f := f) hl hb hh hg hs hstat ho hk hw
    (hN.mono hsub) (fun y hy => hn y (hsub hy))
    (fun y hy => by rw [(he y hy.2).1]; exact hdata y (hsub hy))
    hstable hu' ⟨C,hC.mono hsub⟩
  have hzero (y) (hy : y ∈ M₀) (h : y ∉ V) :
      u y = 0 ∧ gapTangentialGradient M₀ (N y) u y = 0 :=
    ⟨congrArg Prod.fst (hz y hy h),congrArg Prod.snd (hz y hy h)⟩
  obtain ⟨hi,hval⟩ := sv_compact_transfer (G := Q₀) hm ho hw
    (fun y hy => by rw [(he y hy).2]; simp only [svQuadratic, (he y hy).1])
    (fun y hy h => by simp [hz y hy h, svQuadratic]) hQ
  rw [hval]
  refine ⟨hi,hpos,(sv_compact_transfer (G := B₁) hm ho hw ?_ ?_ hB).1,
    (sv_compact_transfer (G := B₂) hm ho hw ?_ ?_ hE).1⟩
  · intro y hy
    simp only [(he y hy).1]
  · intro y hy h
    simp [(hzero y hy h).1]
  · intro y hy
    have hg' : gapTangentialGradient (S ∩ V) (N y) u y = gapTangentialGradient M₀ (N y) u y :=
      congrArg Prod.snd (he y hy).2
    simp only [hg']
  · intro y hy h
    simp [(hzero y hy h).1, (hzero y hy h).2]

end RemovableSingularityLean.LocalGeometry
