/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRareRings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exceptional weight estimate before the later counts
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

theorem band_rare_weight (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) :
    ∃ K : ℝ, 0 < K ∧
    ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) →
    (∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) → ∀ N : ℕ,
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      ∀ {W : E3 → ℝ} {θ J B : ℝ},
      (∀ y ∈ countDomain S M δ i, 0 < W y) →
      bandRegular E3 S (countDomain S M δ i) W → |θ| ≤ 1 → 0 ≤ B →
      (∀ y ∈ countDomain S M δ i, relativeCurvatureRadius S y * ‖bandZ S W θ y‖ ≤ B) →
      let L := δ (i+1)*M
      let T := bandLength L
      ∀ A : Set E3, A ⊆ S ∩ countBand M (i+1) →
      (∀ x ∈ A, bandCutoff L ≤ relativeCurvatureRadius S x) →
      (∫⁻ y in A ∩ bandExceptional S W θ L J, E (W y) ∂radialMeasure) ≤
        E (K * exp ((B+1)/4096) * M / T * exp (-L + 2*J + θ*(1/20)*L)) := by
  obtain ⟨C,K,hC,hK,hball⟩ := band_rare_ball hs hp h
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hlog : 0 < log 2 := log_pos (by norm_num)
  refine ⟨(3/2/log 2 + 1)*(64*C)^3*4*K,by positivity,?_⟩
  intro δ hd hstep N
  filter_upwards [hball hd hstep N,band_domains hs hp h hd hstep N,
    eventually_ge_atTop (1:ℝ),(Finset.eventually_all (Finset.range N)).mpr fun i _ =>
      band_length_small (hd (i+1))] with M hm hdom hM hlen
  intro i hi W θ J B hw hreg hθ hB hZ L T A hA hcut
  let V := A ∩ bandExceptional S W θ L J
  let D := 4*exp ((B+1)/4096)*K * exp (-L + 2*J + θ*(1/20)*L)
  have ht : 0 < T := exp_pos _
  have ht' : T ≤ 1 := (hlen i hi).1.trans (by norm_num)
  have hD : 0 ≤ D := by unfold D; positivity
  have hsub : V ⊆ countInterior S M δ i := by
    intro x hx
    obtain ⟨hxS,hr,hl,hu⟩ := hA hx.1
    rw [Nat.cast_succ] at hl hu
    refine ⟨⟨hxS,hr,by linarith only [hl],by linarith only [hu]⟩,?_⟩
    by_cases h₀ : i = 0
    · exact Or.inl h₀
    have hL : 0 < bandCutoff L := exp_pos _
    have hxD : x ∈ countDomain S M δ (i+1) :=
      ⟨hA hx.1,Or.inr (show bandCutoff L / 10 < _ by linarith only [hL,hcut x hx.1])⟩
    obtain ⟨hz,_,hh⟩ := hdom i hi x hxD _ (Or.inl rfl)
    exact Or.inr (by simpa [bandPoint] using (hh 0 hz).2 h₀)
  have hlocal (x) (hx : x ∈ V) (U) (hu : MeasurableSet U) (hv : U ⊆ countInterior S M δ i)
      (hnear : ∀ y ∈ U, ‖y-x‖ ≤ T/(8*C)*‖x‖) :
      (∫⁻ y in U, E (W y) ∂radialMeasure) ≤ E (D*T^2) := by
    refine (hm i hi hw hreg hθ hB hZ x (hA hx.1) (hcut x hx.1) hx.2 U hu hv hnear).trans_eq ?_
    unfold D T L
    congr 1
    ring
  have hf : V ⊆ initialBand M 0 := fun _ hx => count_band_subset _ _ (hA hx.1).2
  refine (band_rare_rings hM (by positivity : 0 ≤ (64*C)^3 * D / T) hf
    (fun _ => band_rare_shell hC ht ht' hD (band_interior_measurable hs hp M δ i)
      hsub hlocal)).trans_eq ?_
  unfold D
  congr 1
  ring


end RemovableSingularityLean.Weights
