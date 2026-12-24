/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteFinite
public import RemovableSingularityLean.RemovalCriteria.WhitePuncturedChart
public import RemovableSingularityLean.RemovalCriteria.WhiteStabilityExtension
import RemovableSingularityLean.RemovalCriteria.WhiteReturn
import RemovableSingularityLean.RemovalCriteria.WhiteChartStationary
import RemovableSingularityLean.RemovalCriteria.WhiteStationaryPatch
import RemovableSingularityLean.RemovalCriteria.WhiteComparisonHolder
import RemovableSingularityLean.FiniteGenus.CountClosure

/-!
# Reduction of the stable case to curvature in one punctured chart

§1 and §2 and §3. At all sufficiently small scales
one gets a stable stationary surface with uniform coefficient bounds.
Finite total curvature at any one of these scales gives the full
conclusion on the original manifold. Its finiteness is still to be proved.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Set Metric Filter Topology MeasureTheory Bundle Manifold LocalGeometry
open scoped RealInnerProductSpace ContDiff Manifold Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) 1
local notation "P₀" => (B \ {(0 : E3)})

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {G : (x : N) → TangentSpace I₃ x → ℝ}
  [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]
  {S Ω : Set N} {p : N}

theorem white_stable_removal
    (hdir : diskDirichletL4) (hext : diskExtension) (hsch : diskSchauder)
    (hG : elliptic_integrand G) (ho : IsOpen Ω) (hΩ : p ∈ Ω)
    (hs : embedded_surface S) (hp : proper_in S (Ω \ {p}))
    (hstat : stationary G S (Ω \ {p})) (ha : p ∈ closure S)
    (hstable : ∃ W : Set N, IsOpen W ∧ p ∈ W ∧ W ⊆ Ω ∧ stable G S (W \ {p})) :
    let e := chartAt E3 p
    ∃ (r l : ℝ), 0 < r ∧ 0 < l ∧ l ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ r →
      let α := fun y : E3 => e p + t • y
      let M := (α ⁻¹' (e '' (S ∩ e.source))) ∩ B
      let F := fun y v => chartScale (chartIntegrand e G) (e p) t (y, v)
      embedded_surface M ∧ proper_in M P₀ ∧ stationary F M P₀ ∧ stable F M P₀ ∧
      (0 : E3) ∈ closure M ∧
      (∀ y ∈ K,
        (∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) ∧
        (∀ z (b : ℝ), F y (b • z) = |b| * F y z) ∧
        ∀ n : E3, ‖n‖ = 1 →
          (l ≤ F y n ∧ F y n ≤ l⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n l⁻¹ ∧
          ∀ w, ⟪n, w⟫ = 0 → l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) ∧
      ∀ R : ℝ, 0 < R → IntegrableOn (fun x => gapBaseCurvature M x ^ 2)
        (M ∩ ball (0 : E3) R) (surfaceMeasure E3) →
        embedded_surface (closure S ∩ Ω) ∧ stationary G (closure S ∩ Ω) Ω ∧
        (∃ (O : Set N) (s : ℝ) (i : Plane →ₗᵢ[ℝ] E3) (n : E3) (u : Plane → ℝ),
          let D := ball (0 : Plane) s
          IsOpen O ∧ p ∈ O ∧ O ⊆ Ω ∩ e.source ∧ 0 < s ∧
          ‖n‖ = 1 ∧ (∀ y, ⟪n, i y⟫ = 0) ∧ u 0 = 0 ∧
          e '' ((closure S ∩ Ω) ∩ O) = (fun y => e p + i y + u y • n) '' D ∧
          (∀ y ∈ D, ContDiffAt ℝ 2 u y) ∧
          ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ C : ℝ, 0 ≤ C ∧
            ∀ y ∈ D, ∀ z ∈ D,
              ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) z‖ ≤ C * dist y z ^ γ) ∧
        ∀ V : Set N, IsOpen V → V ⊆ Ω → stable G S (V \ {p}) →
          stable G (closure S ∩ Ω) V := by
  intro e
  have he : e ∈ IsManifold.maximalAtlas I₃ ∞ N := IsManifold.chart_mem_maximalAtlas p
  have hep : p ∈ e.source := mem_chart_source E3 p
  obtain ⟨W, hw, hw', hW, hstable⟩ := hstable
  obtain ⟨r, l, hr, hl, hl', hchart⟩ :=
    white_punctured_chart he hep hw hw' hW hG hs hp hstat
  refine ⟨r, l, hr, hl, hl', ?_⟩
  intro t ht ht' α M F
  obtain ⟨hM, hP, hF, hstable', h⟩ := hchart t ht ht'
  have h0 := FiniteGenus.count_chart_closure hep ht ha
  refine ⟨hM, hP, hF, hstable' hstable, h0, h, ?_⟩
  intro R hR hint
  obtain ⟨b, _, n, v, hb, hb', hd, hn, hv, hz, heq, hEmb, hStat, _⟩ :=
    white_finite_filling hdir hext hsch hl (fun y hy =>
      ⟨(h y hy).1, (h y hy).2.1, fun n hn =>
        ⟨((h y hy).2.2 n hn).1.1, ((h y hy).2.2 n hn).2.2⟩⟩) hM hP hF h0 hR hint
  obtain ⟨hS, O, s, i, hO, hOp, hsub, hpos, hr', hi, hu, hg, hcu⟩ :=
    white_return he hep ht hb ho hΩ hs hp ha hn hv hz heq hEmb
  have hfull : stationary G (closure S ∩ Ω) Ω := by
    have hlocal := white_chart_stationary he hep hG ht hp hΩ ha hStat
    rw [closure_inter_eq_insert hp hΩ ha] at hlocal ⊢
    exact white_stationary_patch hG ho hΩ (inter_mem (e.open_source.mem_nhds hep)
      ((e.continuousAt hep).preimage_mem_nhds (ball_mem_nhds _ ht))) hstat hlocal
  refine ⟨hS, hfull, ⟨O, s, i, n, _, hO, hOp, hsub, hpos, hn, hi, hu, hg, hcu, ?_⟩,
    white_stability_extension hG ho hΩ hp ha hS hfull⟩
  exact white_comparison_holder hl (fun x hx => (h x (ball_subset_closedBall hx)).2.1)
    (fun x hx => (h x (ball_subset_closedBall hx)).1)
    (fun x hx n hn => ((h x (ball_subset_closedBall hx)).2.2 n hn).2.2)
    hn hi hd hv hb hb' (mul_pos ht hb) hr'

end RemovableSingularityLean.RemovalCriteria
