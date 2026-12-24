/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSlabBound
public import RemovableSingularityLean.OneSidedCurvature.TubeBallMass
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Area near the large-tilt set in a thin slab

§4. For the stopping argument mark the points with
large tilt directly. All slab points are below twice the scale,
so the low-height tube estimate bounds the whole neighborhood.
Away from it the tilt is small by construction.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

open InnerProductSpace Metric RemovalCriteria
local notation "B" => ball (0 : E3) 1

private theorem tube_slab_scale (A L : ℝ) :
    ∃ c ∈ Ioc (0 : ℝ) (1 / 8), ∀ t ∈ Ioc (0 : ℝ) c,
      6 * L ^ 2 * t ^ 2 ≤ 1 / 8 ∧ A * (8 * t) ^ 2 ≤ 1 / 8 := by
  have h₁ : ContinuousAt (fun t : ℝ => 6 * L ^ 2 * t ^ 2) 0 := by fun_prop
  have h₂ : ContinuousAt (fun t : ℝ => A * (8 * t) ^ 2) 0 := by fun_prop
  have hu : ∀ᶠ t : ℝ in 𝓝 0, 6 * L ^ 2 * t ^ 2 < 1 / 8 ∧ A * (8 * t) ^ 2 < 1 / 8 :=
    (h₁.eventually_lt_const (by norm_num)).and (h₂.eventually_lt_const (by norm_num))
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨min (1 / 8) (d / 2),⟨by positivity,min_le_left _ _⟩,?_⟩
  intro t ht
  have h : t ∈ ball (0 : ℝ) d := by
    rw [mem_ball_zero_iff,Real.norm_of_nonneg ht.1.le]
    exact (ht.2.trans (min_le_right _ _)).trans_lt (half_lt_self hd)
  exact ⟨(hd' h).1.le,(hd' h).2.le⟩

theorem tube_slab_area {L l Λ : ℝ} (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    ∃ C c : ℝ, 0 < C ∧ c ∈ Ioc (0 : ℝ) (1 / 8) ∧
      ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
      ∀ {S U : Set E3} {e : E3} {w : E3 → ℝ} {K : Set E3} {t ε : ℝ},
      let h := graphHeight e w
      let f := tubeTilt S e w
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e)) →
      (∀ z ∈ U, ‖fderiv ℝ w (z - ⟪e,z⟫ • e)‖ ≤ 1) →
      (∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ w) (z - ⟪e,z⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → proper_in S U →
      stationary F S U → stable F S U →
      (∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
        ∃ N : E3 → E3, ContinuousOn N (S ∩ W) ∧
          ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
      (∀ y ∈ S, y + (-h y) • e ∈ U) → 0 ≤ ε → (∀ x ∈ S, |h x| ≤ ε) →
      IsCompact K → t ∈ Ioc (0 : ℝ) c → ε ≤ t →
      cthickening (10 * t) K ⊆ U → cthickening t K ⊆ ball 0 (1 / 4) →
      let Z := {x ∈ S ∩ K | δ ≤ f x}
      μ {y ∈ S | ∃ x ∈ Z, intrinsicEDist S x y < E (6 * t)} ≤
        E (C * ε ^ 2 / t ^ 2) * μ S := by
  obtain ⟨C,A,hC,_,hmass⟩ := tube_ball_mass_uniform hl hL hJ₀ hδ
  obtain ⟨B₀,hB,henergy⟩ := tube_slab_bound hΛ hl hL hJ₀
  obtain ⟨c,hc,hscale⟩ := tube_slab_scale A L
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 8)
  refine ⟨64 * (C * (1 + Real.log 8)) * B₀,c,by positivity,hc,?_⟩
  intro F hb hh hf hell hjoint
    S U e w K t ε h f ho hu he hw hd hm href hs hp hstat hstable hor hfoot hε hheight
    hk ht hεt hth hball Z
  have hb' (x) (hx : x ∈ B) n hn := (hb x hx n hn).1
  have ht' := ht.1
  let V := cthickening (8 * t) K
  have hv : V ⊆ U := (cthickening_mono (by linarith only [ht'] : 8 * t ≤ 10 * t) K).trans hth
  have ht₁ := ht.2.trans hc.2
  have ht₂ : cthickening (2 * t) V ⊆ U := by
    refine (cthickening_cthickening_subset (by positivity) (by positivity) K).trans ?_
    rwa [show 2 * t + 8 * t = 10 * t by ring]
  have hlow (x) (hx : x ∈ S) : graphHeight e w x + 0 < 2 * t := by
    have h₁ : graphHeight e w x ≤ ε := (le_abs_self _).trans (hheight x hx)
    linarith only [h₁,hεt,ht']
  obtain ⟨htD,htA⟩ := hscale t ht
  obtain ⟨Y,_,_,hcov,hy⟩ := hmass hb' hh hf hell hjoint (τ := 0) (η := 1 / 10) ho hu he hw hd hm hs hp hstat
    ⟨ht',ht₁⟩ htD (by norm_num) hk.closure
    (cthickening_mono (by linarith only [ht'] : t ≤ 8 * t) K) hv hball
  let W := {y ∈ S | ∃ z ∈ Y, intrinsicEDist S z y < E (8 * t)}
  have hnear : {y ∈ S | ∃ x ∈ Z, intrinsicEDist S x y < E (6 * t)} ⊆ W := by
    rintro y ⟨hy',x,hx,hxy⟩
    obtain ⟨z,hz,hzx⟩ := hcov x ⟨hx.1,hlow x hx.1.1,hx.2⟩
    refine ⟨hy',z,hz,?_⟩
    have hu' := (intrinsicEDist_triangle S z x y).trans_lt (ENNReal.add_lt_add hzx hxy)
    rwa [← ENNReal.ofReal_add (by positivity) (by positivity),show 2 * t + 6 * t = 8 * t
      by ring] at hu'
  have hη : 1 / 10 * Real.log 8 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
  have he' := hy 8 (by norm_num) hη htA (Subset.refl V)
  have heq : μ W = ∫⁻ y in W, if graphHeight e w y + 0 < 2 * t then (1 : ℝ≥0∞) else 0 ∂μ := by
    rw [← one_mul (μ W),← setLIntegral_const]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (show W ⊆ S from fun _ h => h.1)
      (ae_restrict_mem («μ» := μ) (measurableSet_gap_surface hs))] with y hy'
    rw [ite_eq_left (hlow y hy')]
  have hbd := henergy hb hh hf hell hjoint ho hu he hw hd hm href hs hp hstat hstable hor hfoot hε hheight
    hk.cthickening ⟨ht',by linarith only [ht₁]⟩ ht₂ (1 / 10) (by norm_num)
  refine (measure_mono hnear).trans (heq.trans_le (he'.trans
    ((mul_le_mul_right (mul_le_mul_right hbd _) _).trans_eq ?_)))
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp
  ring


end RemovableSingularityLean.OneSidedCurvature
