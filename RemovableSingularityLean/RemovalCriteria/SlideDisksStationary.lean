/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.SlideDisksRemoval
public import RemovableSingularityLean.RemovalCriteria.SlideDisksEnergy

/-!
# Stationarity after adjoining the puncture

§3. Use the vanishing first variation on the
whole ball and the local finiteness of area proved by the Wulff test.
Changing the normal field at the added point leaves every integral
unchanged. The flow construction then gives the full stationarity test
for the completed embedded surface.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set MeasureTheory
open scoped ENNReal RealInnerProductSpace Manifold

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "B" => ball (0 : E) 1
local notation "P₀" => B \ {(0 : E)}

variable {S W : Set E} {G : E → E → ℝ} {ν : E → E} {l U : ℝ}

private theorem ae_nonzero_surfaceMeasure : ∀ᵐ x ∂(surfaceMeasure E), x ≠ 0 := by
  have := Measure.nullSingletonClass_hausdorff E (d := 2) (by norm_num)
  rw [ae_iff]
  simp [surfaceMeasure]

private theorem restrict_insert_surfaceMeasure (S : Set E) :
    (surfaceMeasure E).restrict (insert 0 S) = (surfaceMeasure E).restrict S := by
  refine Measure.restrict_congr_set (eventuallyEqSet_iff.mpr ?_)
  filter_upwards [ae_nonzero_surfaceMeasure] with x hx
  exact ⟨fun h => Or.resolve_left h hx, Or.inr⟩

private theorem local_completed_area (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E, ‖n‖ = 1 → l ≤ G y n)
    (hp : proper_in S P₀) (hstat : stationary (N := E) G S P₀)
    {r : ℝ} (hr : 0 < r)
    (hfin : (surfaceMeasure E).restrict S (ball 0 r \ {0}) < ∞)
    (ho : IsOpen W) (hk : IsCompact (closure W)) (hw : closure W ⊆ B) :
    MeasurableSet (insert 0 S ∩ W) ∧ surfaceMeasure E (insert 0 S ∩ W) < ∞ := by
  have hm : MeasurableSet S := by
    have he : closure S ∩ P₀ = S := hp.2.antisymm (subset_inter subset_closure hp.1)
    exact he ▸ isClosed_closure.measurableSet.inter
      (isOpen_ball.sdiff isClosed_singleton).measurableSet
  refine ⟨(hm.insert _).inter ho.measurableSet, ?_⟩
  rw [inter_comm, ← Measure.restrict_apply ho.measurableSet,
    restrict_insert_surfaceMeasure, Measure.restrict_apply ho.measurableSet]
  have hsub : closure W \ ball (0 : E) r ⊆ P₀ := by
    rintro x ⟨hx, hx'⟩
    exact ⟨hw hx, fun h => hx' (show x ∈ ball (0 : E) r by
      rw [mem_singleton_iff.mp h]
      exact mem_ball_self hr)⟩
  have ha := punctured_area_lt_top_of_stationary hl hb hstat _
    (hk.diff isOpen_ball) hsub
  rw [Measure.restrict_apply (isOpen_ball.sdiff isClosed_singleton).measurableSet] at hfin
  rw [Measure.restrict_apply (hk.diff isOpen_ball).measurableSet] at ha
  refine lt_of_le_of_lt (measure_mono ?_) ((measure_union_le _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hfin, ha⟩))
  rintro x ⟨hx, hx'⟩
  by_cases h : x ∈ ball (0 : E) r
  · exact Or.inl ⟨⟨h, (hp.1 hx').2⟩, hx'⟩
  · exact Or.inr ⟨⟨subset_closure hx, h⟩, hx'⟩

private theorem normal_after_insert (hs : embedded_surface (insert 0 S))
    (hν : Measurable ν) (hn : ∀ x ∈ S, euclideanUnitNormal S x (ν x)) :
    ∃ η : E → E, Measurable η ∧
      (∀ x ∈ insert 0 S, euclideanUnitNormal (insert 0 S) x (η x)) ∧
      η =ᵐ[surfaceMeasure E] ν := by
  classical
  obtain ⟨η, _, _, hη⟩ := exists_measurable_unit_normal hs
  refine ⟨fun x => if x = 0 then η 0 else ν x,
    Measurable.ite (measurableSet_singleton _) measurable_const hν, ?_, ?_⟩
  · intro x hx
    by_cases hz : x = 0
    · subst x
      simpa using hη _ hx
    simp only [ite_eq_right hz]
    obtain ⟨hu, f, hf, he⟩ := hn x (Or.resolve_left hx hz)
    refine ⟨hu, f, hf.congr (eventuallyEqSet_iff.mpr ?_), he⟩
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with y hy
    exact ⟨Or.inr, fun h => Or.resolve_left h hy⟩
  · filter_upwards [ae_nonzero_surfaceMeasure] with x hx
    exact ite_eq_right hx

/-- Once insertion gives an embedded surface, Wulff growth and the first
variation on the ball imply stationarity of that exact extension. -/
theorem stationary_insert_of_embedded (hl : 0 < l) (hlu : l ≤ U)
    (hh : ∀ y ∈ B, ∀ (z : E) (t : ℝ), G y (t • z) = |t| * G y z)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry G) (y, z))
    (hb : ∀ y ∈ B, ∀ z, ‖z‖ = 1 → l ≤ G y z ∧ G y z ≤ U)
    (hell : ∀ y ∈ B, ∀ z, ‖z‖ = 1 → ∀ v : E, ⟪z, v⟫ = 0 →
      l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G y)) z v v)
    (hr : ∀ y ∈ B, ∀ z, ‖z‖ = 1 →
      ‖fderiv ℝ (fun p => G p z) y‖ ≤ U ∧ ‖fderiv ℝ (G y) z‖ ≤ U ∧
      ‖fderiv ℝ (fun p => gradient (G p) z) y‖ ≤ U ∧
      ‖fderiv ℝ (fun p => fderiv ℝ (gradient (G p)) z) y‖ ≤ U)
    (hp : proper_in S P₀) (hs : embedded_surface S) (hstat : stationary (N := E) G S P₀)
    (he : embedded_surface (insert 0 S)) :
    stationary (N := E) G (insert 0 S) B := by
  obtain ⟨_, _, _, _, _, _, hpow⟩ := wulff_power_and_stationarity_of_surface hl hlu
  obtain ⟨ν, hν, _, hn, _, _, _, _, hfin, hvar⟩ := hpow hh hg hb hell hr hp.1 hs hstat
  obtain ⟨r, hr', hrfin, _⟩ := (eventually_mem_nhdsWithin.and hfin).exists
  obtain ⟨η, hη, hηn, heq⟩ := normal_after_insert he hν hn
  refine stationary_of_euclidean_firstVariation hh
    (fun y hy z hz => (hg y hy z hz).of_le (by norm_num)) he
    (fun _ ho hk hw => local_completed_area hl (fun y hy z hz => (hb y hy z hz).1)
      hp hstat hr' hrfin ho hk hw) hη hηn ?_
  intro Y hY hk hsub
  rw [restrict_insert_surfaceMeasure]
  refine Eq.trans (integral_congr_ae ?_) (hvar Y hY hk hsub).2
  filter_upwards [ae_restrict_of_ae heq] with x hx
  rw [hx]

/-- The comparison argument and the Wulff test together give embeddedness
and stationarity of the extension in the unit ball from a single matching
piece in a sufficiently small dilated cylinder. -/
theorem stationary_extension_of_one_comparison_piece (hl : 0 < l) (hlu : l ≤ U)
    (hh : ∀ y ∈ B, ∀ (z : E) (t : ℝ), G y (t • z) = |t| * G y z)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry G) (y, z))
    (hb : ∀ y ∈ B, ∀ z, ‖z‖ = 1 → l ≤ G y z ∧ G y z ≤ U)
    (hell : ∀ y ∈ B, ∀ z, ‖z‖ = 1 → ∀ v : E, ⟪z, v⟫ = 0 →
      l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G y)) z v v)
    (hr : ∀ y ∈ B, ∀ z, ‖z‖ = 1 →
      ‖fderiv ℝ (fun p => G p z) y‖ ≤ U ∧ ‖fderiv ℝ (G y) z‖ ≤ U ∧
      ‖fderiv ℝ (fun p => gradient (G p) z) y‖ ≤ U ∧
      ‖fderiv ℝ (fun p => fderiv ℝ (gradient (G p)) z) y‖ ≤ U) :
    ∃ d h₀ : ℝ, 0 < d ∧ 0 < h₀ ∧
    ∀ {S : Set E} {h : ℝ} {w : E} {v : ℝ → E → ℝ},
      proper_in S P₀ → embedded_surface S → stationary (N := E) G S P₀ →
      0 < h → h ≤ h₀ → ‖w‖ = 1 → comparisonDisks (fun y => G (h • y)) w v d →
      let T := (fun x : E => h • x) ⁻¹' S
      ∀ V : Set T, IsOpen V →
        (∀ x ∈ V, ‖diskBase w x‖ < 1 ∧ |⟪w, (x : E)⟫| ≤ 1 / 2) →
        (0 : E) ∈ closure (Subtype.val '' V) →
        (∀ x ∈ frontier V, ‖diskBase w x‖ = 1 ∧ graphHeight w (v 0) x = 0) →
        v 0 0 = 0 ∧ S =ᶠ[𝓝 (0 : E)] (fun x : E => h • x) '' puncturedDisk w (v 0) ∧
          embedded_surface (insert 0 S) ∧ stationary (N := E) G (insert 0 S) B := by
  obtain ⟨d, h₀, hd, hh₀, hp⟩ := embedded_extension_of_one_comparison_piece hl
    (fun y hy z hz => (hb y hy z hz).1) hh hg hl hell
  refine ⟨d, h₀, hd, hh₀, ?_⟩
  intro S h w v hproper hs hstat hpos hsmall hw hv T V ho hcy hz hbdy
  obtain ⟨hv₀, he, hemb⟩ := hp hproper hs hstat hpos hsmall hw hv V ho hcy hz hbdy
  exact ⟨hv₀, he, hemb,
    stationary_insert_of_embedded hl hlu hh hg hb hell hr hproper hs hstat hemb⟩

end RemovableSingularityLean.RemovalCriteria
