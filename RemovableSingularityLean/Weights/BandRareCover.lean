/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCentralLabel
public import RemovableSingularityLean.Weights.InitialEnlarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The central labels cover a ball at a fixed fraction of the counting scale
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

theorem band_rare_cover (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : ℝ}, 0 < d → ∀ᶠ M : ℝ in atTop,
      ∀ {x : E3} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ},
      x ∈ S ∩ initialBand M (-1) → bandCutoff (d*M) ≤ relativeCurvatureRadius S x →
      d = δ (i+1) → bandFrame S M δ i x p n s a →
      let T := bandLength (d*M)
      ∀ y ∈ S, ‖y-x‖ ≤ T/(8*C)*‖x‖ →
        ∃ j ∈ s, |a j x| ≤ T/8 ∧
          intrinsicEDist S (bandHit p n a j x) y < ENNReal.ofReal (T*‖x‖) := by
  obtain ⟨C,hC,H⟩ := band_central_return hs hp h
  refine ⟨C,hC,?_⟩
  intro d hd
  filter_upwards [H hd 1 zero_lt_one,band_length_small hd,
    initial_small (by norm_num : (0:ℝ) < 1/2) (-1)] with M hm hT hh
  intro x δ i p n s a hx hcut he hf T y hy hnear
  have hr := hx.2.1
  have hb : closedBall x (cappedRadius S (‖x‖/100) x) ⊆ P₀ := by
    intro w hw
    have hw' := (mem_closedBall.mp hw).trans (cappedRadius_le_cap (by positivity) S x)
    rw [dist_eq_norm] at hw'
    refine ⟨mem_ball_zero_iff.mpr ?_,?_⟩
    · linarith only [norm_le_norm_sub_add w x,hw',(hh x hx.2).2.2]
    intro h₀
    rw [show w = 0 from h₀,zero_sub,norm_neg] at hw'
    linarith only [hr,hw']
  have ht : 0 < T := exp_pos _
  have hlen : T/(8*C) ≤ 1 * bandIntermediate (d*M) := by
    rw [one_mul]
    exact (div_le_self ht.le (by linarith only [hC])).trans hT.2
  obtain ⟨z,hz,hstep,hd'⟩ := hm x hx hb hcut y hy
    (hnear.trans (mul_le_mul_of_nonneg_right hlen hr.le))
  obtain ⟨hshort,hsmall⟩ := band_central_size hC ht hr hnear
  have hstep' : z = x ∨ tubeNormalStep S (T/8*‖x‖) x z := by
    rcases hstep with h|⟨m,hm,t,ht,hz'⟩
    · exact Or.inl h
    exact Or.inr ⟨m,hm,t,⟨ht.1,ht.2.trans hshort⟩,hz'⟩
  obtain ⟨hpx,_,_,_,_,_,hsg,_,hmem,ha,_⟩ := hf
  have hn := hsg.self_of_nhds
  rw [hpx] at hn
  obtain ⟨j,hj,hjt,hjz⟩ := band_central_label (n := n) hs hx.1 hr ht hn hz hstep'
  have hj' : j ∈ s := (hmem _).mpr (by rw [hpx,← he]; exact hj)
  refine ⟨j,hj',by rw [ha j hj'];exact hjt,?_⟩
  rw [bandHit,hpx,ha j hj',hjz,intrinsicEDist_comm]
  exact hd'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (mul_pos ht hr)).mpr hsmall)


end RemovableSingularityLean.Weights
