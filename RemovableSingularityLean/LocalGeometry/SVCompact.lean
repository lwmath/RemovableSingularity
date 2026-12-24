/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVCompactLip
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.LocalGeometry.JOCoercive

/-!
# Curvature control throughout the punctured ball

§2. Choose one frame before all compactly supported
Lipschitz speeds. Both the Jacobi form and the curvature estimate
are integrated over the full oriented surface in the punctured ball.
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

/-- The window and the number of charts involved in the approximation
do not enter the stability constant. -/
theorem sv_compact_stability
    (hl : 0 < l) (hb : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hg : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hs : embedded_surface S) (hstat : stationary F S U)
    (hN : ContinuousOn N M₀) (hn : ∀ y ∈ M₀, euclideanUnitNormal S y (N y))
    (hstable : stable F S U)
    (hL : 0 ≤ L)
    (h₂ : ∀ y ∈ M₀, ‖D (D (Function.uncurry F)) (y,N y)‖ ≤ L)
    (h₃ : ∀ y ∈ M₀, ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (y,N y)‖ ≤ L)
    (hell : ∀ y ∈ M₀, ∀ v, ⟪N y,v⟫ = 0 → l * ‖v‖ ^ 2 ≤ joP F (y,N y) v v) :
    ∃ e : E3 → Fin 2 → E3,
      (∀ y ∈ M₀, ‖N y‖ = 1 ∧
        (∀ v w, ⟪a y v,w⟫ = ⟪v,a y w⟫) ∧ a y (N y) = 0 ∧
        Orthonormal ℝ (e y) ∧ (∀ i, ⟪N y,e y i⟫ = 0) ∧
        joCurvature F (y,N y) (e y) (fun i => a y (e y i)) = 0) ∧
      ∀ φ : E3 → ℝ, HasCompactSupport ((S ∩ U).domRestrict φ) →
        (∃ C, LipschitzOnWith C φ M₀) →
        let Q := fun y => svQuadratic F M₀ N e (y,svJet M₀ N φ y)
        let B := fun y => (∑ i, ‖a y (e y i)‖ ^ 2) * φ y ^ 2
        let E := fun y => ‖gapTangentialGradient M₀ (N y) φ y‖ ^ 2 + φ y ^ 2
        IntegrableOn Q M₀ μ ∧ 0 ≤ (∫ y in M₀, Q y ∂μ) ∧
        IntegrableOn B M₀ μ ∧ IntegrableOn E M₀ μ ∧
        (∫ y in M₀, B y ∂μ) ≤ ((L ^ 2 / l + 3 * L) / (l / 2)) * ∫ y in M₀, E y ∂μ := by
  have ho : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hm : MeasurableSet M₀ := (measurableSet_gap_surface hs).inter ho.measurableSet
  have hcov := sv_cover hs ho hN hn
  obtain ⟨e, hdata⟩ := sv_surface_fields (M := M₀) hl hb hh hg hs hstat
    (fun _ hy => ⟨hy.1,hy.2.1⟩) hcov
  refine ⟨e,hdata,?_⟩
  intro φ hu hLip Q B E
  obtain ⟨hQ,hpos,hB,hE⟩ := sv_compact_lipschitz hl hb hh hg hs hstat hN hn
    hstable hdata hu hLip
  refine ⟨hQ,hpos,hB,hE,?_⟩
  have ha := ae_restrict_mem («μ» := μ) hm
  have hreg (y) (hy : y ∈ M₀) := hg y hy.2.1 _
    (norm_ne_zero_iff.mp ((hn y hy).1.trans_ne one_ne_zero))
  refine jo_coercive_of_form (X := id) (N := N) (F := F)
    (e := e) (A := fun y i => a y (e y i)) hl hL
    (ha.mono fun y hy => hreg y hy) (ha.mono fun y hy => h₂ y hy)
    (ha.mono fun y hy => h₃ y hy) (ha.mono fun y hy => hell y hy)
    (ha.mono fun y hy => (hdata y hy).1) (ha.mono fun y hy => (hdata y hy).2.2.2.1)
    ?_ φ (fun y => gapTangentialGradient M₀ (N y) φ y) hQ hB hE hpos
  filter_upwards [ha] with y hy
  intro i
  obtain ⟨_,hsym,hz,_⟩ := hdata y hy
  rw [← hsym, hz, inner_zero_left]

end RemovableSingularityLean.LocalGeometry
