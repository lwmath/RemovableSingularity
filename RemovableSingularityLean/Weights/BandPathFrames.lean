/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathExtend
public import RemovableSingularityLean.Weights.BandPathAxis
public import RemovableSingularityLean.Weights.BandPathThreshold
public import RemovableSingularityLean.Weights.BandPathRec
public import RemovableSingularityLean.Weights.BandCount
public import RemovableSingularityLean.Weights.BandRetract
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A single enlarged ordered list for every sufficiently short path
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

variable {X : ℝ → E3} {v : E3} {t θ B ℓ : ℝ} {W : E3 → ℝ}
local notation "I" => Set.Icc (0:ℝ) 1

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "r₀" => cappedRadius S (‖X 0‖ / 100) (X 0)

theorem band_path_frames (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀)
    (hd : ∀ i, 0 < δ i) (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) (N : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ {X : ℝ → E3} {ℓ : ℝ},
      MapsTo X I (countDomain S M δ (i+1)) → DifferentiableOn ℝ X I →
      0 < ℓ → ℓ ≤ 1/524288 → (∀ t ∈ I, ‖derivWithin X I t‖ ≤ ℓ * cappedRadius S (‖X 0‖ / 100) (X 0)) →
      ∃ (s : Finset ℝ) (a : ℝ → E3 → ℝ) (n : E3 → E3) (p : ℝ → E3 → E3),
        (∀ t ∈ I, bandPathFrame S M δ i (X t) (p t) n s a) ∧
        ∀ t ∈ I, ∀ j ∈ s, |a j (X t)| ≤ bandIntermediate (δ (i+1)*M) := by
  obtain ⟨C,K,hC,hw⟩ := band_path_walls hs h hd N
  filter_upwards [hw,band_path_domain h hd hstep N,hball,
    initial_small (by norm_num : (0:ℝ) < 1/2) 0,
    (Finset.eventually_all (Finset.range N)).mpr fun i _ =>
      band_path_threshold (hd (i+1)) (2*C*(2*C))] with M hw' hdom hb hh hsize
  intro i hi X ℓ hX hD hℓ hu hv
  have z : (0:ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  have hr (t) (ht : t ∈ I) : 0 < ‖X t‖ := (hX ht).1.2.1
  have hS : MapsTo X I S := fun _ ht => (hX ht).1.1
  have hhalf (t) (ht : t ∈ I) := (hh _ (count_band_subset _ _ (hX ht).1.2)).2.2
  have hwin := band_path_window hs hp hX hD hℓ hu hv
  obtain ⟨n,hn⟩ := band_path_axis hs hp (hS z) (hr 0 z)
    (hb _ (count_band_subset _ _ (hX z).1.2))
  have hn' (t) (ht : t ∈ I) := hn (X t) (hwin 0 z t ht).1
  have H (t) (ht : t ∈ I) := hw' i hi _ (hX ht) n ((hn' t ht).2.self_of_nhdsWithin (hS ht))
  let T := bandLength (δ (i+1)*M)
  let U := 2*C*T
  let R := bandIntermediate (δ (i+1)*M)
  have ht : 0 < T := exp_pos _
  have hc : 1 ≤ 2*C := by linarith only [hC]
  have htu : T ≤ U := le_mul_of_one_le_left ht.le hc
  have hru : 2*C*U ≤ R := by unfold U;rw [← mul_assoc];exact (hsize i hi).2
  have hur : U ≤ R := (le_mul_of_one_le_left (ht.le.trans htu) hc).trans hru
  have hus : U ≤ 1/4 := hur.trans (hsize i hi).1
  have hx := hr 0 z
  have hfin := band_atoms_finite hx (H 0 z).1
    (div_pos (cappedRadius_pos hs (show 0 < ‖X 0‖/100 by positivity) (hS z))
      (by norm_num : (0:ℝ) < 16384))
    (band_atoms_compact hp (band_segment_inside (H 0 z).1 hx (hhalf 0 z) hus))
    (C := C) (H := K) (ε := 1/4) (fun j hj => (H 0 z).2.2 j ⟨hj.1.trans hur,hj.2⟩)
  have hl := band_path_extend hs hS hr hn' hwin hC ht (le_refl U) hru
    (K := K) (fun t ht => (H t ht).2.2)
  obtain ⟨s,a,ha⟩ := band_path_list hp hS hD.continuousOn hr hn' ht htu hur
    (fun t ht => band_segment_inside (H t ht).1 (hr t ht) (hhalf t ht) (htu.trans hus))
    (fun t ht => (H t ht).2.1) hfin hl
  have hp' (t) (ht : t ∈ I) := band_retract hs (hS ht) (hr t ht)
  choose! p he using hp'
  refine ⟨s,a,n,p,?_,fun t ht => (ha t ht).2⟩
  intro t ht
  refine ⟨hX ht,(ha t ht).1,?_,he t ht⟩
  intro j hj
  exact hdom i hi _ (hX ht) _ (H t ht).1 _ ⟨(ha t ht).2 j hj,
    ((ha t ht).1.2.2.2.2.self_of_nhdsWithin (hS ht)).2.2.1 _ hj⟩


end RemovableSingularityLean.Weights
