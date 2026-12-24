/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLocalBorel
import RemovableSingularityLean.Weights.BandCount
import RemovableSingularityLean.Weights.InitialEnlarge
import RemovableSingularityLean.LocalGeometry.TangentNormal

/-!
# Measurability on the actual normalization region

§6. Properness excludes additional intersections with
the closure. Both orientations agree with the pointwise update.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)


open RemovalCriteria MeasureTheory
open scoped InnerProductSpace
local notation "μ" => surfaceMeasure E3

theorem band_measurable {S : Set E3} (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i) (N : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ R : Set E3, MeasurableSet R →
      R ⊆ countDomain S M δ (i+1) →
      ∀ {W : E3 → ℝ}, Measurable W →
      ∀ {k : ℝ → ℝ}, Continuous k → Function.support k ⊆ Icc (-1) 1 →
      ∀ {J : ℝ}, 0 < J → ∀ θ : ℝ,
      Measurable (R.indicator (countPhi S W k θ (δ (i+1)*M) J)) := by
  refine (Finset.eventually_all _).mpr ?_
  intro i _
  filter_upwards [band_count hs hp h (hd (i+1)),band_length_small (hd (i+1)),
    initial_small (by norm_num : (0:ℝ) < 1/2) 0] with M hm hT hsmall
  intro R hr hR W hw k hk hk' J hJ θ
  let L := δ (i+1)*M
  let T := bandLength L
  obtain ⟨F,hF,hrep⟩ := band_borel hw hk hk' hJ S θ L
  refine band_local_borel hs (fun _ hx => (hR hx).1.1) hr hF ?_
  intro x hx n hn
  obtain ⟨hx',hcut⟩ := hR hx
  have ha := hm i x hx' (hcut.resolve_left (by omega))
  obtain ⟨hr',_,hhalf⟩ := hsmall x (count_band_subset _ _ hx'.2)
  have hn' : ‖n‖ = 1 := by
    rcases hn with rfl|rfl <;> simp only [norm_neg,norm_gapBaseNormal hs hx'.1]
  have he : bandAtoms (closure S) x n T = bandAtoms S x n T := by
    ext t
    exact ⟨fun ht => ⟨ht.1,hp.2 ⟨ht.2,band_segment_inside hn' hr' hhalf hT.1 t ht.1⟩⟩,
      fun ht => ⟨ht.1,subset_closure ht.2⟩⟩
  rw [hrep x n he (ha n hn).2.1]
  rcases hn with rfl|rfl
  · rfl
  exact band_phi_neg (ha _ (Or.inl rfl)).2.1 W k θ J

end RemovableSingularityLean.Weights
