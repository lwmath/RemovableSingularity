/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

import RemovableSingularityLean.FiniteGenus.CountClosure
public import RemovableSingularityLean.RemovalCriteria.ComparisonFromCircle
public import RemovableSingularityLean.FiniteGenus.CountChart
public import RemovableSingularityLean.RemovalCriteria.WhiteCompletion
public import RemovableSingularityLean.FiniteGenus.CountDirections
public import RemovableSingularityLean.FiniteGenus.SlideWindow
public import RemovableSingularityLean.FiniteGenus.LevelAnnuli
public import RemovableSingularityLean.FiniteGenus.StationaryLevels
import RemovableSingularityLean.FiniteGenus.Sard
public import RemovableSingularityLean.FiniteGenus.DirectionAreaEuclidean
public import RemovableSingularityLean.RemovalCriteria.WhiteAnnuli
public import RemovableSingularityLean.RemovalCriteria.WhiteAngle
public import RemovableSingularityLean.RemovalCriteria.WhiteDecay
public import RemovableSingularityLean.RemovalCriteria.WhiteHolder
import RemovableSingularityLean.RemovalCriteria.WhiteReturn
import RemovableSingularityLean.RemovalCriteria.WhiteChartStationary
import RemovableSingularityLean.RemovalCriteria.WhiteStationaryPatch
import RemovableSingularityLean.RemovalCriteria.WhiteComparisonHolder
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# From the disk family to a single punctured graph in the rescaled chart

§1 and §3. Use the same chart, scale,
surface and genus bound for the count, normalized curvature integral,
decay, radial critical points, annuli and C²,¼ boundary graphs. At an accumulation
point, solve the comparison equation for a selected trace. This gives
the embedded stationary extension and an exact graph for every Hölder
exponent below one on the manifold. Stability transfer is proved here within the chart ball.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Set Metric Filter Topology MeasureTheory Bundle Manifold LocalGeometry RemovalCriteria
open scoped ENNReal RealInnerProductSpace ContDiff Manifold Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0 : E3) 1
local notation "P₀" => (B \ {(0 : E3)})
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "f₀" => (fun y : E3 => ‖y‖ ^ 2 / 2)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}
  [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]
  {S Ω : Set N} {p : N} {t : ℝ}

/-- The topology formulas are explicit. Construct the family of stationary
graphs with small joint derivatives, center it and construct
the implicit label, its direction estimates, the regular cut, the level annuli,
the sliding comparison and the a.e. count in the same chart. -/
theorem radial_minima_of_disk_family
    (hdir : diskDirichletL4) (hext : diskExtension) (hsch : diskSchauder)
    (hcircle : compact_curve_formula) (hcollar : signed_bicollar)
    (hclass : compact_surface_formula) (hph : outward_index_formula)
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hep : p ∈ e.source) (ho : IsOpen Ω) (hΩ : p ∈ Ω)
    (hG : elliptic_integrand G) (hs : embedded_surface S) (hp : proper_in S (Ω \ {p}))
    (hstat : stationary G S (Ω \ {p}))
    (hgen : ∃ W : Set N, IsOpen W ∧ p ∈ W ∧ W ⊆ Ω ∧ finite_genus (S ∩ (W \ {p}))) :
    ∃ (g₀ : ℕ) (r : ℝ), 0 < r ∧ ∀ t : ℝ, 0 < t → t ≤ r →
      let α := fun y : E3 => e p + t • y
      let M := (α ⁻¹' (e '' (S ∩ e.source))) ∩ B
      let F := fun y v => chartScale (chartIntegrand e G) (e p) t (y, v)
      ∃ hM : embedded_surface M, proper_in M P₀ ∧ genus_sum_le M g₀ ∧
      ∃ R : ℝ, 0 < R ∧ R < 1 / 4 ∧ regular_radius M 0 R ∧
        let W := M ∩ closedBall (0 : E3) R
        IntegrableOn (fun x => gapBaseCurvature M x ^ 2) W (surfaceMeasure E3) ∧
        Tendsto (fun x => ‖x‖ * gapBaseCurvature M x) (𝓝[M] 0) (𝓝 0) ∧
        Tendsto (fun x => ‖surfaceProjection hM x x‖ / ‖x‖) (𝓝[M] 0) (𝓝 1) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝[M] 0,
          ∀ n φ, normal_chart M x n φ → |⟪x, n⟫| / ‖x‖ < ε) ∧
        (∀ ε : ℝ, 0 < ε → ∃ D ∈ Ioo (0 : ℝ) 1, surface_critical M 0 D f₀ = ∅ ∧
          ∀ᶠ h in 𝓝[>] (0 : ℝ),
            let L := M ∩ sphere (0 : E3) (h / 2)
            let T := Ioo (0 : ℝ) (D ^ 2 / 2)
            2 * h < D ∧ Finite (ConnectedComponents L) ∧
            (∃ (g : (ConnectedComponents L × Circle) ≃ₜ L)
                (E : ((ConnectedComponents L × Circle) × T) ≃ₜ (M ∩ ball (0 : E3) D : Set E3)),
              (∀ z, ConnectedComponents.mk (g z) = z.1) ∧
              ∀ z, f₀ (E z).val = z.2.val ∧ whiteTravel hM D (g z.1).val (E z).val) ∧
            ∃ n : E3, ‖n‖ = 1 ∧
              (∀ z ∈ M, ‖z‖ ≤ 2 * h → |⟪z, n⟫| ≤ ε * h ∧
                (h / 2 ≤ ‖z‖ → ‖surfaceProjection hM z n‖ ≤ ε / 4)) ∧
              ∀ x : L,
                let J := (Subtype.val : L → E3) '' connectedComponent x
                let Y := M ∩ {y | ‖y - ⟪y, n⟫ • n‖ = h}
                let C := {z ∈ Y | ‖z‖ ∈ Icc (h / 2) (2 * h) ∧ ∃ y ∈ J, whiteTravel hM D y z}
                ∃ (i : ℂ →ₗᵢ[ℝ] E3) (H : C ≃ₜ Circle) (w : Circle → ℝ),
                  (∀ v : E3, ⟪v, n⟫ = 0 ↔ ∃ z, i z = v) ∧ Continuous w ∧
                  (∀ u : Circle, (H.symm u).val = h • i u.val + w u • n) ∧
                  (∀ u : Circle, |w u| ≤ ε * h) ∧
                  let b := fun θ => w (Circle.exp θ)
                  ContDiff ℝ 2 b ∧ (∀ θ, |deriv b θ| ≤ ε * h ∧ |deriv (deriv b) θ| ≤ ε * h) ∧
                  ∀ t s : ℝ, |deriv (deriv b) s - deriv (deriv b) t| ≤
                    ε * h * |s - t| ^ (1 / 4 : ℝ)) ∧
        (p ∈ closure S → ∃ d : ℝ, 0 < d ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0 : ℝ),
          ∃ (n : E3) (j : ℂ →ₗᵢ[ℝ] E3) (a : Circle → ℝ),
            ‖n‖ = 1 ∧ (∀ z : E3, ⟪z,n⟫ = 0 ↔ ∃ u, j u = z) ∧
            Continuous a ∧ (∀ u, |a u| ≤ ε) ∧
            (let b := fun t => a (Circle.exp t)
             ContDiff ℝ 2 b ∧ (∀ t, |deriv b t| ≤ ε ∧ |deriv (deriv b) t| ≤ ε) ∧
             ∀ t s : ℝ, |deriv (deriv b) s - deriv (deriv b) t| ≤ ε * |s - t| ^ (1 / 4 : ℝ)) ∧
            ∃ v : ℝ → E3 → ℝ, comparisonDisks (fun y => F (h • y)) n v d ∧
              (∀ s ∈ Icc (-1 : ℝ) 1, ∀ u : Circle, v s (j u.val) = a u + s) ∧
              (∀ u : Circle, v 0 (j u.val) = a u) ∧
              v 0 0 = 0 ∧ M =ᶠ[𝓝 (0 : E3)] (fun x : E3 => h • x) '' puncturedDisk n (v 0) ∧
              embedded_surface (insert 0 M) ∧ stationary (N := E3) F (insert 0 M) B ∧
              embedded_surface (closure S ∩ Ω) ∧ stationary G (closure S ∩ Ω) Ω ∧
                (∃ (O : Set N) (r : ℝ) (i : Plane →ₗᵢ[ℝ] E3),
                  let a := t * h
                  let u := fun y : Plane => a * (v 0 ∘ i) (a⁻¹ • y)
                  IsOpen O ∧ p ∈ O ∧ O ⊆ Ω ∩ e.source ∧ 0 < r ∧ r ≤ a * (1 / 32) ∧
                  (∀ y, ⟪n, i y⟫ = 0) ∧ u 0 = 0 ∧
                  e '' ((closure S ∩ Ω) ∩ O) =
                    (fun y => e p + i y + u y • n) '' ball (0 : Plane) r ∧
                  (∀ y ∈ ball (0 : Plane) r, ContDiffAt ℝ 2 u y) ∧
                  ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ C : ℝ, 0 ≤ C ∧
                    ∀ y ∈ ball (0 : Plane) r, ∀ z ∈ ball (0 : Plane) r,
                      ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) z‖ ≤ C * dist y z ^ γ) ∧
              ∀ V : Set E3, IsOpen V → V ⊆ B → stable (N := E3) F M (V \ {0}) →
                stable (N := E3) F (insert 0 M) V) ∧
        ∃ d : ℝ, 0 < d ∧ d < 1 ∧ regular_radius M 0 d ∧
          (∀ x ∈ M ∩ closedBall (0 : E3) d, ∀ n φ, normal_chart M x n φ →
            (∀ v, 1 / 2 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (f₀ ∘ φ)) 0 v v) ∧
            Function.Injective (fderiv ℝ (fderiv ℝ (f₀ ∘ φ)) 0)) ∧
          (∀ x ∈ surface_critical M 0 d f₀, ∀ᶠ y in 𝓝[M] x, y ≠ x → ‖x‖ < ‖y‖) ∧
          (surface_critical M 0 d f₀).Finite ∧
          ∃ r : ℝ, 0 < r ∧ r < d ∧ surface_critical M 0 r f₀ = ∅ ∧
            ∀ t : ℝ, 0 < t → t ≤ r → regular_radius M 0 t := by
  obtain ⟨g₀, r, l, hr, hl, hchart⟩ :=
    count_chart_of_finite_genus he hep ho hΩ hG hs hp hstat hgen
  let F₀ := fun y v => chartScale (chartIntegrand e G) (e p) r (y, v)
  obtain ⟨_, _, _, _, hbase⟩ := hchart r hr le_rfl
  obtain ⟨δ, s, hδ, hs₀, hcmp⟩ := signed_window_sliding (G := F₀) hl
    (fun x hx n hn => ((hbase x (ball_subset_closedBall hx)).2.2 n hn).1)
    (fun x hx => (hbase x (ball_subset_closedBall hx)).2.1)
    (fun x hx => (hbase x (ball_subset_closedBall hx)).1) hl
    (fun x hx n hn => ((hbase x (ball_subset_closedBall hx)).2.2 n hn).2)
    (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨ρ₀, hρ₀, hfamily⟩ := stationary_levels (F := F₀) hdir hext hsch hl
    (fun x hx => (hbase x (ball_subset_closedBall hx)).2.1)
    (fun x hx => (hbase x (ball_subset_closedBall hx)).1)
    (fun x hx n hn => ((hbase x (ball_subset_closedBall hx)).2.2 n hn).2)
    hδ zero_lt_one
  refine ⟨g₀, min r (min s ρ₀ * r), lt_min hr (mul_pos (lt_min hs₀ hρ₀) hr), ?_⟩
  intro t ht ht' α M F
  obtain ⟨hM, hP, hgen', hF, h⟩ := hchart t ht (ht'.trans (min_le_left _ _))
  obtain ⟨R, hR, hρ, hreg⟩ :=
    exists_regular_radius_between hM 0 (by norm_num : (0 : ℝ) < 1 / 4)
  have hR' : R < 1 := hρ.trans (by norm_num)
  refine ⟨hM, hP, hgen', R, hR, hρ, hreg, ?_⟩
  intro W
  have heq : (fun x => F₀ ((t / r) • x)) = F := by
    funext x z
    simp only [F₀, F, chartScale, smul_smul, mul_div_cancel₀ _ hr.ne']
  have ht₀ := div_pos ht hr
  have ht₁ : t / r ≤ min s ρ₀ := (div_le_iff₀ hr).mpr (ht'.trans (min_le_right _ _))
  have hsmall := ht₁.trans (min_le_left _ _)
  obtain ⟨U, ℓ, hcenter, hjoint, hleaves⟩ := hfamily _ ht₀ (ht₁.trans (min_le_right _ _))
  rw [heq] at hleaves
  let I := Icc (-(1 / 2 : ℝ)) (1 / 2)
  let H := fun d : E3 => fun x : E3 => U (x,d)
  let K := (insert (0 : E3) W : Set E3)
  have hstat' : stationary (N := E3) (fun x => F₀ ((t / r) • x)) M P₀ := by
    rw [heq]
    exact hF
  have hB : closedBall (0 : E3) R ⊆ ball 0 (1 / 4) := closedBall_subset_ball hρ
  have hK : K ⊆ ball (0 : E3) (1 / 4) :=
    insert_subset (mem_ball_self (by norm_num)) (inter_subset_right.trans hB)
  have hu (d) (hd : ‖d‖ = 1) (x) (hx : x ∈ W) := (hjoint d hd x (hB hx.2)).2.1
  have hgrad (d) (hd : ‖d‖ = 1) (x) (hx : x ∈ W) := (hjoint d hd x (hB hx.2)).2.2.1
  have hN (d) (hd : ‖d‖ = 1) (x) (hx : x ∈ ball (0 : E3) (1 / 4)) :=
    (hjoint d hd x hx).2.2.2.1
  have herr (d) (hd : ‖d‖ = 1) (x) (hx : x ∈ ball (0 : E3) (1 / 4)) :=
    (hjoint d hd x hx).2.2.2.2.1
  have hzero (d) (hd : ‖d‖ = 1) (x) (hx : x ∈ W) := (hjoint d hd x (hB hx.2)).2.2.2.2.2.1
  have h0 (d) (hd : ‖d‖ = 1) := (hcenter d hd).1
  have hgraph (d) (hd : ‖d‖ = 1) (x) (hx : x ∈ W) :
      ∀ᶠ y in 𝓝 x, U (y,d) ∈ I ∧ ℓ d (U (y,d)) y = 0 ∧ AntitoneOn (fun s => ℓ d s y) I := by
    filter_upwards [isOpen_ball.mem_nhds (hB hx.2)] with y hy
    obtain ⟨ht,_,_,_,_,_,he,ha,_⟩ := hjoint d hd y hy
    have hi := Ioo_subset_Icc_self ht
    exact ⟨hi,(he _ hi).mpr rfl,ha.antitoneOn⟩
  have hreg' (d) (hd : ‖d‖ = 1) (x) (hx : x ∈ W) :=
    (hjoint d hd x (hB hx.2)).2.2.2.2.2.2.2.2.2 _ (Ioo_subset_Icc_self (hjoint d hd x (hB hx.2)).1)
  have hcont (d) (hd : ‖d‖ = 1) : ContinuousOn (H d) (closedBall 0 R) :=
    fun x hx => (((hjoint d hd x (hB hx)).2.1).continuousAt.comp
      (f := fun y => (y,d)) (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt
  let q := (⟨0, mem_insert 0 W⟩ : K)
  have hslide (d : E3) (hd : ‖d‖ = 1) :
      ∀ v : E3 → ℝ, (v = H d ∨ v = -H d) →
      ∀ V : Set K, IsOpen V → q ∉ V → Disjoint V (outer_rim M 0 R) → q ∈ closure V →
      ∀ s : ℝ, 0 < s → ∃ z ∈ frontier V, z ≠ q ∧ v z.val < s := by
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have hconn : ContinuousOn (Function.uncurry (ℓ d)) (I ×ˢ K) := by
      rintro ⟨s,x⟩ ⟨hs,hx⟩
      have hc := (hjoint d hd x (hK hx)).2.2.2.2.2.2.2.2.2 s hs
      exact (hc.1.continuousAt.comp (f := Prod.swap)
        (continuous_swap.continuousAt (x := (s,x)))).continuousWithinAt
    have hend (x) (hx : x ∈ K) : ℓ d (1 / 2) x < 0 ∧ 0 < ℓ d (-(1 / 2)) x := by
      obtain ⟨ht,_,_,_,_,_,he,ha,_⟩ := hjoint d hd x (hK hx)
      have hi := Ioo_subset_Icc_self ht
      have hz := (he _ hi).mpr rfl
      exact ⟨(ha hi (right_mem_Icc.mpr (by norm_num)) ht.2).trans_eq hz,
        hz.symm.trans_lt (ha (left_mem_Icc.mpr (by norm_num)) hi ht.1)⟩
    refine hcmp (W := ℓ d) (u := H d) ht₀ hsmall hM hP hstat' hR hR' hR'.le
      hhalf hhalf hhalf hd (fun a ha => (hleaves d hd a ha).1) ?_ hconn ?_
      (fun x hx => (hjoint d hd x (hK hx)).2.2.2.2.2.2.2.2.1) (h0 d hd) ?_ hend
    · rw [heq]
      exact fun a ha x hx => (hleaves d hd a ha).2 x (hB (ball_subset_closedBall hx.2))
    · intro x hx y hy
      have hyB := (convex_ball (0 : E3) R).segment_subset (mem_ball_self hR) hx.2 hy
      have h := (hleaves d hd 0 (by constructor <;> norm_num)).2 y (hB (ball_subset_closedBall hyB))
      exact ⟨h.1.differentiableAt (by norm_num), h.2.1⟩
    · have hz := (hcenter d hd).2
      rintro x (rfl | hx)
      · simp [H, h0 d hd, hz]
      have h := (hgraph d hd x hx).self_of_nhds
      exact ⟨h.1, h.2.1⟩
  have hh (x : E3) (hx : x ∈ B) := (h x (ball_subset_closedBall hx)).2.1
  have hw : W ⊆ M ∩ B := inter_subset_inter_right _ (closedBall_subset_ball hR')
  have hfixed (d : E3) (hd : ‖d‖ = 1) (x : E3) (hx : x ∈ W) :
      let f := ℓ d (U (x, d))
      ContDiffAt ℝ 2 f x ∧ leafOperator F f x (leafNormal f x) = 0 := by
    intro f
    obtain ⟨hJ,_,_,_,_,_,he,_⟩ := hjoint d hd x (hB hx.2)
    have hz := (he _ (Ioo_subset_Icc_self hJ)).mpr rfl
    obtain ⟨hv, hf⟩ := hleaves d hd _ hJ
    obtain ⟨hcf, _, _, _, hgf⟩ := hf x (hB hx.2)
    have hxB := (hw hx).2
    refine ⟨hcf, leafOperator_zero_signed_of_graphEquationAt
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hxB) hh)
      (fun z hz => ((h x (ball_subset_closedBall hxB)).1 z hz).of_le (by norm_num))
      hv hcf hz ?_ (.inl rfl)⟩
    simpa only [leafPoint, hz, neg_zero, zero_smul, add_zero] using hgf
  have hcircles (d : E3) (hd : ‖d‖ = 1) (v : E3 → ℝ) (hv : v = H d ∨ v = -H d)
      (a : ℝ) (ha : 0 < a) (hrg : regular_height M 0 R v a)
      (_ : a ∉ (v ∘ Subtype.val) '' rim_critical M 0 R v) : level_annuli M 0 R v a := by
    have hu' (x : E3) (hx : x ∈ W) : ContDiffAt ℝ 1 (H d) x :=
      (hu d hd x hx).comp (f := fun y => (y, d)) x (contDiffAt_id.prodMk contDiffAt_const)
    apply level_annuli_of_regular_height hcircle hcollar hM hP hR' hR hreg _ _ _ hrg ha
    · rcases hv with rfl | rfl
      · exact hcont d hd
      · exact (hcont d hd).neg
    · rcases hv with rfl | rfl
      · exact hu'
      · exact fun x hx => (hu' x hx).neg
    · rcases hv with rfl | rfl
      · exact h0 d hd
      · exact (congrArg Neg.neg (h0 d hd)).trans neg_zero
  have hcount := (generic_saddle_count (R := R) (u := U) (ℓ := ℓ) hclass hph (hgen'.mono (fun _ hx => hx.1))
    hM hP hR' hR hreg hu hgrad
    (fun n hn x hx => hN n hn x (closedBall_subset_ball hρ hx.2))
    (fun n hn x hx => herr n hn x (closedBall_subset_ball hρ hx.2))
    hzero hgraph (fun d hd x hx => (hfixed d hd x hx).1) (fun d hd x hx => (hreg' d hd x hx).1)
    (fun d hd x hx => (hreg' d hd x hx).2.1) (fun d hd x hx => (hreg' d hd x hx).2.2)
    hcont h0 hslide hcircles hR' hl
    (fun x hx n hn => ((h x (ball_subset_closedBall hx)).2.2 n hn).1)
    hh (fun x hx z hz => ((h x (ball_subset_closedBall hx)).1 z hz).of_le (by norm_num))
    (fun x hx n hn => ((h x (ball_subset_closedBall (hw hx).2)).2.2 n hn).2) hF
    (fun d hd x hx => (hfixed d hd x hx).2)).1
  have hi := (integrable_gapBaseCurvature_sq_of_chart hM hP hρ hR hR' hreg hh
    (fun x hx => (h x hx).1) (fun x hx n hn => hl.trans_le ((h x hx).2.2 n hn).1)
    (fun x hx n hn v hv hv' => (mul_pos hl (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv'))).trans_le
      (((h x hx).2.2 n hn).2 v hv)) hF (fun n hn x hx => (hu n hn x hx).differentiableAt one_ne_zero)
    hN herr g₀ hcount).2
  have hd := white_decay_of_finite_curvature hl
    (fun x hx n hn => ((h x (ball_subset_closedBall hx)).2.2 n hn).1)
    hh (fun x hx => (h x (ball_subset_closedBall hx)).1)
    (fun x hx n hn => ((h x (ball_subset_closedBall hx)).2.2 n hn).2)
    hM hF hR hP (hi.mono_set (inter_subset_inter_right _ ball_subset_closedBall))
  obtain ⟨htan, hnormal⟩ := white_radial_angle hM hP hd
  obtain ⟨C, hC, hest⟩ := white_interior_modulus hl hh
    (fun x hx => (h x (ball_subset_closedBall hx)).1)
    (fun x hx n hn => ((h x (ball_subset_closedBall hx)).2.2 n hn).2)
    (1 / 16) (by constructor <;> norm_num)
  rw [show (1 : ℝ) / 16 / 2 = 1 / 32 by norm_num] at hest
  have htrace := white_trace_estimate hl
    (fun x hx n hn => ((h x (ball_subset_closedBall hx)).2.2 n hn).1)
    hh (fun x hx z hz => ((h x (ball_subset_closedBall hx)).1 z hz).of_le (by norm_num))
    hM hF hP hd hC hest
  refine ⟨hi, hd, htan, hnormal, ?_, ?_, white_radial_window hM hP hd⟩
  case refine_2 =>
    intro ha
    obtain ⟨d, hd₀, hfill⟩ :=
      white_single_disk hl hM hP hF (count_chart_closure hep ht ha) h hd hC htrace
    obtain ⟨η', hη', ρ, hρ', hbuild⟩ := comparison_from_circle hdir hext hsch hl hh
      (fun x hx => (h x (ball_subset_closedBall hx)).1)
      (fun x hx n hn => ((h x (ball_subset_closedBall hx)).2.2 n hn).2) (lt_min hd₀ one_pos)
    refine ⟨min d 1, lt_min hd₀ one_pos, ?_⟩
    intro ε hε
    filter_upwards [hfill (min ε η') (lt_min hε hη'), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hρ'),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
      with b hpiece hb hb₁ hb'
    obtain ⟨n, j, a, hn, hj, ha₁, ha₂, ha₃, hsol⟩ := hpiece
    have hsmall : diskAngular a (min ε η') := ⟨ha₂, ha₃⟩
    obtain ⟨v, hv, hshift, hval⟩ := hbuild b (by rw [abs_of_pos (show 0 < b from hb)]; exact hb₁)
      n j a hn (fun z => by rw [real_inner_comm]; exact hj z) ha₁ (hsmall.mono (min_le_right _ _))
    have hsmall' := hsmall.mono (min_le_left _ _)
    refine ⟨n, j, a, hn, hj, ha₁, hsmall'.1, hsmall'.2, v, hv, hshift, hval, ?_⟩
    obtain ⟨hz, heq, hEmb, hStat, hStable⟩ := hsol v (hv.mono (min_le_left _ _)) hval
    obtain ⟨hS, hgraph⟩ := white_return he hep ht (show 0 < b from hb) ho hΩ hs hp ha hn hv
      hz heq hEmb
    have hfull : stationary G (closure S ∩ Ω) Ω := by
      have hlocal := white_chart_stationary he hep hG ht hp hΩ ha hStat
      rw [closure_inter_eq_insert hp hΩ ha] at hlocal ⊢
      exact white_stationary_patch hG ho hΩ (inter_mem (e.open_source.mem_nhds hep)
        ((e.continuousAt hep).preimage_mem_nhds (ball_mem_nhds _ ht))) hstat hlocal
    obtain ⟨O', r', i, hO, hOp, hsub, hr, hr', hi, hu, heq', hcu⟩ := hgraph
    refine ⟨hz, heq, hEmb, hStat, hS, hfull, ⟨O', r', i, hO, hOp, hsub, hr, hr', hi, hu,
      heq', hcu, ?_⟩, hStable⟩
    exact white_comparison_holder hl hh
      (fun x hx => (h x (ball_subset_closedBall hx)).1)
      (fun x hx n hn => ((h x (ball_subset_closedBall hx)).2.2 n hn).2)
      hn hi (min_le_right _ _) hv (show 0 < b from hb) hb' (mul_pos ht hb) hr'
  intro ε hε
  obtain ⟨D, hD, hz, hgraph⟩ := white_end_graph_holder hM hP hd hC htrace ε hε
  obtain ⟨a, ha, _, hann⟩ := white_finite_annuli hM hP hd
  obtain ⟨d, hd₀, _, hprod⟩ := white_regular_product hM hP hd
  refine ⟨D, hD, hz, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hgraph,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd₀)] with s hs₀ hsG hsa hsd
  intro L T
  have hspos : 0 < s := hs₀
  have hs' : 2 * s < D := hsG.1
  obtain ⟨hfin, g, _, hg, _⟩ := hann (s / 2) (half_pos hspos)
    ((half_lt_self hspos).trans hsa)
  obtain ⟨E, hE⟩ := white_radial_product hM hP hD.1 hD.2 hz (half_pos hspos) (by linarith)
  obtain ⟨n, hn, hinner, hb⟩ := hsG.2
  refine ⟨hs', hfin, ⟨g, (g.prodCongr (Homeomorph.refl T)).trans E, hg,
    fun z => hE (g z.1, z.2)⟩, n, hn, hinner, ?_⟩
  intro x J
  obtain ⟨hc, ht₀, _⟩ := hprod (s / 2) (half_pos hspos) ((half_lt_self hspos).trans hsd)
  let : ChartedSpace ℝ L := ht₀.some
  have : LocallyConnectedSpace L := ChartedSpace.locallyConnectedSpace ℝ L
  have : CompactSpace L := isCompact_iff_compactSpace.mp hc
  refine hb J (image_subset_iff.mpr fun y _ => y.property)
    (isClosed_connectedComponent.isCompact.image continuous_subtype_val)
    (isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact mem_nhds_subtype_iff_nhdsWithin.mp (isOpen_connectedComponent.mem_nhds hy)

end RemovableSingularityLean.FiniteGenus
