/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRareSum
public import RemovableSingularityLean.Weights.BandRareScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The local weighted area estimate at an exceptional center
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

open AffineMap
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "s₀" => cappedRadius S (‖x‖ / 100) x

variable {e : E3} {j : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ} {a₀ : ℝ}

variable {c y w : E3} {C K b : ℝ}

open scoped ENNReal
local notation "E" => ENNReal.ofReal

theorem band_rare_ball (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) :
    ∃ C K : ℝ, 1 ≤ C ∧ 0 < K ∧
    ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
    (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) → ∀ N : ℕ,
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      ∀ {W : E3 → ℝ} {θ J B : ℝ},
      (∀ y ∈ countDomain S M δ i, 0 < W y) →
      bandRegular E3 S (countDomain S M δ i) W → |θ| ≤ 1 → 0 ≤ B →
      (∀ y ∈ countDomain S M δ i, relativeCurvatureRadius S y * ‖bandZ S W θ y‖ ≤ B) →
      let L := δ (i+1)*M
      let T := bandLength L
      ∀ x ∈ S ∩ countBand M (i+1),
      bandCutoff L ≤ relativeCurvatureRadius S x → x ∈ bandExceptional S W θ L J →
      ∀ A : Set E3, MeasurableSet A → A ⊆ countInterior S M δ i →
      (∀ y ∈ A, ‖y-x‖ ≤ T/(8*C)*‖x‖) →
      (∫⁻ y in A, E (W y) ∂radialMeasure) ≤
        E ((4*exp ((B+1)/4096)*K*T^2) * exp (-L + 2*J + θ*(1/20)*L)) := by
  obtain ⟨C,hC,hcover⟩ := band_rare_cover hs hp h
  obtain ⟨K,hK,harea⟩ := band_rare_area
  refine ⟨C,K,hC,hK,?_⟩
  intro δ hd hstep N
  filter_upwards [band_frame hs hp h hd hstep N,
    (Finset.eventually_all (Finset.range N)).mpr fun i _ => hcover (hd (i+1)),
    (Finset.eventually_all (Finset.range N)).mpr fun i _ => band_rare_scales hs h (hd (i+1))]
    with M hf hc hscale
  intro i hi W θ J B hw hreg hθ hB hZ L T x hx hcut hex A hA hsub hnear
  have hr := hx.2.1
  have hL : 0 < bandCutoff L := exp_pos _
  have ht : 0 < T := exp_pos _
  have hx' : x ∈ S ∩ initialBand M (-1) := by
    obtain ⟨h₁,h₂,h₃⟩ := hx.2
    rw [Nat.cast_succ] at h₂ h₃
    exact ⟨hx.1,h₁,by linarith only [h₂,Nat.cast_nonneg (α := ℝ) i],
      by linarith only [h₃,Nat.cast_nonneg (α := ℝ) i]⟩
  have hxD : x ∈ countDomain S M δ (i+1) :=
    ⟨hx,Or.inr (show bandCutoff L / 10 < _ by linarith only [hcut,hL])⟩
  obtain ⟨p,n,s,a,hf'⟩ := hf i hi x hxD
  have H := hscale i hi x ⟨hx.1,count_band_subset _ _ hx.2⟩ hcut
  refine band_rare_sum hs hA hr (exp_pos _) hK.le hf' hex ?_ ?_
  · intro y hy
    have hy' := (hsub hy).1.1
    obtain ⟨j,hj,hj',hjy⟩ := hc i hi hx' hcut rfl hf' y hy' (hnear y hy)
    exact ⟨j,Finset.mem_filter.mpr ⟨hj,hj'⟩,hy',hjy⟩
  intro j hj
  obtain ⟨hj,hjt⟩ := Finset.mem_filter.mp hj
  obtain ⟨hpx,_,_,_,_,_,hsg,_,_,_,_,hmem,_⟩ := hf'
  have hn := hsg.self_of_nhds
  rw [hpx] at hn
  have hn' : ‖n x‖ = 1 := by
    have hn₀ := norm_gapBaseNormal hs hx.1
    rcases hn with h|h <;> simpa only [h,norm_neg] using hn₀
  let z := bandHit p n a j x
  have hz : z ∈ countDomain S M δ i := (hmem j hj).2.2.2
  have hdist : ‖z-x‖ ≤ T*‖x‖ := by
    rw [show z = bandPoint (p x) (n x) (a j x) from rfl,hpx,band_point_dist hn']
    exact mul_le_mul_of_nonneg_right (hjt.trans (show T/8 ≤ T by linarith only [ht])) hr.le
  obtain ⟨_,hh,hz'⟩ := H z hz.1.1 hdist
  refine ⟨(hw z hz).le,harea hs hp hz.1.1 hh (mul_pos ht hr)
    (hz'.trans (by linarith only [hz',mul_pos ht hr])),?_⟩
  intro y hy
  have hyS := hy.2.1
  have hy' := H y hyS ((hnear y hy.1).trans (mul_le_mul_of_nonneg_right
    (div_le_self ht.le (by linarith only [hC])) hr.le))
  refine ⟨hy'.1,band_weight_comparison hs hp hw hreg hθ hB hZ (hsub hy.1) hz.1.1 ?_⟩
  rw [intrinsicEDist_comm]
  exact hy.2.2.trans_le (ENNReal.ofReal_le_ofReal hy'.2.2)


end RemovableSingularityLean.Weights
