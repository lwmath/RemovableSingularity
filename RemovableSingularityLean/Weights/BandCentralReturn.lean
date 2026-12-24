/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCentralFoot
public import RemovableSingularityLean.Weights.BandPathLift
public import RemovableSingularityLean.OneSidedCurvature.TubeAmbientSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every sufficiently close sheet meets a controlled central segment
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

theorem band_central_return (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : ℝ}, 0 < d → ∀ A : ℝ, 0 < A → ∀ᶠ M : ℝ in atTop,
      ∀ x ∈ S ∩ initialBand M (-1),
      let s := cappedRadius S (‖x‖/100) x
      closedBall x s ⊆ P₀ → bandCutoff (d*M) ≤ relativeCurvatureRadius S x →
      ∀ y ∈ S, ‖y-x‖ ≤ A * bandIntermediate (d*M) * ‖x‖ →
      ∃ z ∈ S, (z = x ∨ tubeNormalStep S (C * ‖y-x‖) x z) ∧
        intrinsicEDist S y z ≤ ENNReal.ofReal (3 * ((1+C) * ‖y-x‖)) := by
  obtain ⟨C,K,hC,hK,hcomp⟩ := h
  let η := (1/2) / (1 + 2*K)
  have heta : 0 < η := by unfold η; positivity
  have heta₁ : η ≤ 1 := (div_le_iff₀ (by positivity : 0 < 1+2*K)).mpr
    (by linarith only [hK])
  have heta₂ : (1+2*K)*η ≤ min (1/2:ℝ) 1 := by
    unfold η
    rw [mul_div_cancel₀ _ (by positivity : (1+2*K) ≠ 0)]
    norm_num
  refine ⟨C,hC,?_⟩
  intro d hd A hA
  filter_upwards [hcomp d hd (2*A) η heta,
    tube_ambient_separation (by norm_num : (1/1000:ℝ) < 1/20) hd A
      (by norm_num : (0:ℝ) < 1/1048576)] with M hm hsep
  intro x hx s hball hcut y hy hnear
  have hL : 0 < bandCutoff (d*M) := exp_pos _
  have hx' := hx.2.1
  have hdist : ‖y-x‖ ≤ s / 1048576 := by
    have H : bandCutoff (d*M) / 80 ≤ s / ‖x‖ := by
      exact le_trans (by linarith only [hL]) hcut
    exact hnear.trans ((hsep hx' H).trans_eq (by ring))
  obtain ⟨p,hp',hpx,hrel,hdis,halt,hshort⟩ := band_central_foot hs hp hx hball hdist
  rcases halt with hpy|⟨n,hn,t,ht,hpy⟩
  · subst p
    refine ⟨x,hx.1,Or.inl rfl,?_⟩
    rw [intrinsicEDist_comm]
    exact hshort.trans (ENNReal.ofReal_le_ofReal (by
      linarith only [mul_le_mul_of_nonneg_right hC (norm_nonneg (y-x))]))
  have hthreshold : bandCutoff (d*M) / 20 ≤ relativeCurvatureRadius S p := by
    linarith only [hcut,hrel,hL]
  have hlen : t ≤ 2*A*bandIntermediate (d*M)*‖p‖ := by
    refine (ht.2.trans hnear).trans ?_
    have hi : 0 ≤ bandIntermediate (d*M) := sqrt_nonneg _
    exact (mul_le_mul_of_nonneg_left hpx (show 0 ≤ A * bandIntermediate (d*M) by
      positivity)).trans_eq (by ring)
  have hf := (hm p hp').2 hthreshold n hn t ht.1 hlen (hpy ▸ hy)
  have hb : 0 < cappedRadius S (‖p‖/100) p / 16384 :=
    div_pos (cappedRadius_pos hs (div_pos hp'.2.1 (by norm_num)) hp'.1) (by norm_num)
  have hl := tube_fixed_lift hs hb hK heta heta₁ heta₂ hf
  have ht' : t ≤ ‖p + t • n - x‖ := by rw [← hpy]; exact ht.2
  rw [hpy]
  obtain ⟨z,hz,hstep,hd'⟩ := band_central_lift hs hx.1 hb hC hl hdis ht'
  exact ⟨z,hz,Or.inr hstep,hd'⟩


end RemovableSingularityLean.Weights
