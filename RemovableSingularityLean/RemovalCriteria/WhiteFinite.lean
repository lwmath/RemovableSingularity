/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonFromCircle
public import RemovableSingularityLean.RemovalCriteria.WhiteCompletion
public import RemovableSingularityLean.RemovalCriteria.WhiteDecay
import RemovableSingularityLean.RemovalCriteria.WhiteTraceEstimate
import RemovableSingularityLean.RemovalCriteria.WhiteReturn
import RemovableSingularityLean.RemovalCriteria.WhiteComparisonHolder
import Mathlib.Tactic.NormNum

/-!
# Filling a puncture from finite total curvature

§3. Use a single trace and comparison disk on the whole
inner piece. No genus bound, stability assumption or topology formula
enters the construction. The disk is fixed before the Hölder exponent.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set MeasureTheory LocalGeometry
open scoped RealInnerProductSpace ContDiff Manifold

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "B" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) 1

theorem white_finite_filling
    (hdir : diskDirichletL4) (hext : diskExtension) (hsch : diskSchauder)
    {S : Set E3} {F : E3 → E3 → ℝ} {l R : ℝ} (hl : 0 < l)
    (h : ∀ y ∈ K,
      (∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) ∧
      (∀ z (b : ℝ), F y (b • z) = |b| * F y z) ∧
      ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧
        ∀ w, ⟪n, w⟫ = 0 → l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    (hs : embedded_surface S) (hp : proper_in S (B \ {0}))
    (hstat : stationary (N := E3) F S (B \ {0})) (ha : (0 : E3) ∈ closure S)
    (hR : 0 < R) (hint : IntegrableOn (fun x => gapBaseCurvature S x ^ 2)
      (S ∩ ball (0 : E3) R) (surfaceMeasure E3)) :
    ∃ (b d : ℝ) (n : E3) (v : ℝ → E3 → ℝ), 0 < b ∧ b < 1 / 4 ∧ d ≤ 1 ∧ ‖n‖ = 1 ∧
      comparisonDisks (fun y => F (b • y)) n v d ∧ v 0 0 = 0 ∧
      S =ᶠ[𝓝 (0 : E3)] (fun x : E3 => b • x) '' puncturedDisk n (v 0) ∧
      embedded_surface (insert 0 S) ∧ stationary (N := E3) F (insert 0 S) B ∧
      ∀ V : Set E3, IsOpen V → V ⊆ B → stable (N := E3) F S (V \ {0}) →
        stable (N := E3) F (insert 0 S) V := by
  have hh := fun x (hx : x ∈ B) => (h x (ball_subset_closedBall hx)).2.1
  have hc := fun x (hx : x ∈ B) => (h x (ball_subset_closedBall hx)).1
  have hm := fun x (hx : x ∈ B) n hn => ((h x (ball_subset_closedBall hx)).2.2 n hn).1
  have he := fun x (hx : x ∈ B) n hn => ((h x (ball_subset_closedBall hx)).2.2 n hn).2
  have hd := white_decay_of_finite_curvature hl hm hh hc he hs hstat hR hp hint
  obtain ⟨C, hC, hest⟩ := white_interior_modulus hl hh hc he
    (1 / 16) (by constructor <;> norm_num)
  rw [show (1 : ℝ) / 16 / 2 = 1 / 32 by norm_num] at hest
  have htrace := white_trace_estimate hl hm hh
    (fun x hx z hz => (hc x hx z hz).of_le (by norm_num)) hs hstat hp hd hC hest
  obtain ⟨d, hd₀, hfill⟩ := white_single_disk hl hs hp hstat ha h hd hC htrace
  obtain ⟨η, hη, ρ, hρ, hbuild⟩ :=
    comparison_from_circle hdir hext hsch hl hh hc he (lt_min hd₀ one_pos)
  have hw : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b ∧ b < ρ ∧ b < 1 / 4 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hρ),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
      with b hb hb₁ hb' using ⟨hb, hb₁, hb'⟩
  obtain ⟨b, ⟨n, j, a, hn, hj, ha₁, ha₂, ha₃, hsol⟩, hb₀, hb₁, hb'⟩ :=
    ((hfill η hη).and hw).exists
  obtain ⟨v, hv, _, hval⟩ := hbuild b (by rwa [abs_of_pos hb₀])
    n j a hn (fun z => by rw [real_inner_comm]; exact hj z) ha₁ ⟨ha₂, ha₃⟩
  exact ⟨b, min d 1, n, v, hb₀, hb', min_le_right _ _, hn, hv,
    hsol v (hv.mono (min_le_left _ _)) hval⟩

/-- The extension is one graph in a neighborhood of the origin. -/
theorem white_finite_total_curvature
    (hdir : diskDirichletL4) (hext : diskExtension) (hsch : diskSchauder)
    {S : Set E3} {F : E3 → E3 → ℝ} {l R : ℝ} (hl : 0 < l)
    (h : ∀ y ∈ K,
      (∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) ∧
      (∀ z (b : ℝ), F y (b • z) = |b| * F y z) ∧
      ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧
        ∀ w, ⟪n, w⟫ = 0 → l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    (hs : embedded_surface S) (hp : proper_in S (B \ {0}))
    (hstat : stationary (N := E3) F S (B \ {0})) (ha : (0 : E3) ∈ closure S)
    (hR : 0 < R) (hint : IntegrableOn (fun x => gapBaseCurvature S x ^ 2)
      (S ∩ ball (0 : E3) R) (surfaceMeasure E3)) :
    embedded_surface (insert 0 S) ∧ stationary (N := E3) F (insert 0 S) B ∧
    (∀ V : Set E3, IsOpen V → V ⊆ B → stable (N := E3) F S (V \ {0}) →
      stable (N := E3) F (insert 0 S) V) ∧
    ∃ (O : Set E3) (r : ℝ) (i : Plane →ₗᵢ[ℝ] E3) (n : E3) (u : Plane → ℝ),
      let D := ball (0 : Plane) r
      IsOpen O ∧ 0 ∈ O ∧ O ⊆ B ∧ 0 < r ∧
      ‖n‖ = 1 ∧ (∀ y, ⟪n, i y⟫ = 0) ∧ u 0 = 0 ∧
      insert 0 S ∩ O = (fun y => i y + u y • n) '' D ∧
      (∀ y ∈ D, ContDiffAt ℝ 2 u y) ∧
      ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ C : ℝ, 0 ≤ C ∧
        ∀ y ∈ D, ∀ z ∈ D,
          ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) z‖ ≤ C * dist y z ^ γ := by
  have hh := fun x (hx : x ∈ B) => (h x (ball_subset_closedBall hx)).2.1
  have hc := fun x (hx : x ∈ B) => (h x (ball_subset_closedBall hx)).1
  have he := fun x (hx : x ∈ B) n hn => ((h x (ball_subset_closedBall hx)).2.2 n hn).2
  obtain ⟨b, _, n, v, hb₀, hb', hd, hn, hv, hz, heq, hEmb, hStat, hStable⟩ :=
    white_finite_filling hdir hext hsch hl h hs hp hstat ha hR hint
  have h0 : (0 : E3) ∈ B := mem_ball_self one_pos
  have hsub : S ⊆ B := hp.1.trans sdiff_subset
  have hid : OpenPartialHomeomorph.refl E3 ∈ IsManifold.maximalAtlas 𝓘(ℝ, E3) ∞ E3 :=
    IsManifold.chart_mem_maximalAtlas (0 : E3)
  obtain ⟨_, O, r, i, hO, hOp, hsub', hr, hr', hi, hu, hg, hcu⟩ :=
    white_return hid (by simp) one_pos hb₀ isOpen_ball h0 hs hp ha hn hv hz
      (by simpa [inter_eq_self_of_subset_left hsub] using heq)
      (by simpa [inter_eq_self_of_subset_left hsub] using hEmb)
  refine ⟨hEmb, hStat, hStable, O, r, i, n, _, hO, hOp, hsub'.trans inter_subset_left,
    hr, hn, hi, hu, ?_, hcu, ?_⟩
  · rw [closure_inter_eq_insert hp h0 ha] at hg
    simpa using hg
  exact white_comparison_holder hl hh hc he hn hi hd hv hb₀ hb'
    (mul_pos one_pos hb₀) hr'

end RemovableSingularityLean.RemovalCriteria
