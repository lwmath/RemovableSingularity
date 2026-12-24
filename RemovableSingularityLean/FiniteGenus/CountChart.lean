/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.GenusTransportChart
public import RemovableSingularityLean.RemovalCriteria.WhitePuncturedChart

/-!
# The punctured unit ball for the genus argument

§1 and §2. Center a chart at the actual puncture
and restrict the rescaled surface to the open unit ball. Keep the
original genus budget, properness, and the same stationary integrand.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Set Metric Filter Topology MeasureTheory Bundle Manifold LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff Manifold Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) 1
local notation "P₀" => (B \ {(0 : E3)})

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}
  [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]
  {S Ω : Set N} {p : N} {t : ℝ}

/-- For every sufficiently small scale the actual punctured chart
has the geometric and coefficient bounds used in the count and White's
criterion, with one genus budget and one ellipticity parameter. -/
theorem count_chart_of_finite_genus (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hep : p ∈ e.source) (ho : IsOpen Ω) (hΩ : p ∈ Ω)
    (hG : elliptic_integrand G) (hs : embedded_surface S) (hp : proper_in S (Ω \ {p}))
    (hstat : stationary G S (Ω \ {p}))
    (hgen : ∃ W : Set N, IsOpen W ∧ p ∈ W ∧ W ⊆ Ω ∧ finite_genus (S ∩ (W \ {p}))) :
    ∃ (g₀ : ℕ) (r l : ℝ), 0 < r ∧ 0 < l ∧ ∀ t : ℝ, 0 < t → t ≤ r →
      let α := fun y : E3 => e p + t • y
      let M := (α ⁻¹' (e '' (S ∩ e.source))) ∩ B
      let F := fun y v => chartScale (chartIntegrand e G) (e p) t (y, v)
      embedded_surface M ∧ proper_in M P₀ ∧ genus_sum_le M g₀ ∧ stationary F M P₀ ∧
      ∀ y ∈ K,
        (∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) ∧
        (∀ z (b : ℝ), F y (b • z) = |b| * F y z) ∧
        ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧
          ∀ w, ⟪n, w⟫ = 0 → l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w := by
  obtain ⟨g₀, hg⟩ := exists_genus_sum_le_chartScale (E := E3) hp.1 hgen
  obtain ⟨d, hd, hgen'⟩ := hg e hep
  obtain ⟨b, l, hb, hl, _, hchart⟩ :=
    white_punctured_chart he hep ho hΩ Subset.rfl hG hs hp hstat
  refine ⟨g₀, min d b, l, lt_min hd hb, hl, ?_⟩
  intro t ht htr α M F
  obtain ⟨htd, htb⟩ := le_min_iff.mp htr
  obtain ⟨hM, hproper, htest, _, hell⟩ := hchart t ht htb
  refine ⟨hM, hproper, (hgen' t ht htd).mono (inter_subset_inter_right _ ball_subset_closedBall),
    htest, ?_⟩
  intro y hy
  obtain ⟨hc, hh, h⟩ := hell y hy
  exact ⟨hc, hh, fun n hn => ⟨(h n hn).1.1, (h n hn).2.2⟩⟩

end RemovableSingularityLean.FiniteGenus
