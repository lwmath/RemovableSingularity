/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPolarError
import RemovableSingularityLean.IntrinsicFlux.FluxAngularRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Replacing the transverse rotation rate by the inverse radius

§5. Use the same polar defect as in the two-moment
estimate. Keep the error proportional to its absolute value and
the geometric curvature.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology

local notation "Q" => ℝ × ℝ

theorem flux_polar_rate {S U : Set E3} {A : Q → E3 × E3} {d δ t θ : ℝ}
    {j m : ℝ → ℝ}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d))) (ht : t ∈ Ioo 0 (2*d))
    (hjac : ∀ r ∈ Ico 0 (2*d),
      let L := fderiv ℝ (fun y => (A y).1) (r,θ)
      ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧
      ⟪L (0,1), L (0,1)⟫ = j r ^ 2 ∧ HasDerivAt j (m r) r ∧ r/2 ≤ j r)
    (r₀ : ℝ) :
    fluxPolarError A r₀ (t,θ) = m t / j t - 1 / (r₀+t) := by
  have hh (r) (h : r ∈ Ioo 0 (2*d)) : r ∈ Ioo (-δ) (2*d) :=
    ⟨(neg_lt_zero.mpr hδ).trans h.1,h.2⟩
  have hw (r) (h : r ∈ Ioo 0 (2*d)) :
      ⟪(massAngular A (r,θ)).1,(massAngular A (r,θ)).1⟫ = j r ^ 2 := by
    have hf := ((hA r (hh r h) θ).2.differentiableAt one_ne_zero).hasFDerivAt
    have h' := (hjac r ⟨h.1.le,h.2⟩).2.2.1
    rw [show fderiv ℝ (fun y => (A y).1) (r,θ) = _ from hf.fst.fderiv] at h'
    exact h'
  obtain ⟨_,_,_,hj,hj'⟩ := hjac t ⟨ht.1.le,ht.2⟩
  have hpj := (half_pos ht.1).trans_le hj'
  have ha := flux_angular_rate hA isOpen_Ioo hs hp ho (hh t ht) θ hj
    ((isOpen_Ioo.eventually_mem ht).mono hw)
  simp only [fluxPolarError,ha,← real_inner_self_eq_norm_sq,hw t ht]
  congr 1
  field_simp

theorem flux_polar_cancel {s m u k M σ C L W a b r : ℝ} (hs : 0 < s)
    (hu : u = m - 1/s) (hr : |r| ≤ 2*M*k)
    (ha : |a - (r+b)| ≤ C + σ*k) (hW : |W + m * r| ≤ 2*L*(k^2+k)) :
    |W + (a-b)/s| ≤ 2*L*(k^2+k) + |u| * (2*M*k) + (C + σ*k)/s := by
  have hid : W + (a-b)/s = (W + m*r - u*r) + (a-(r+b))/s := by
    rw [hu]
    ring
  have h₁ : |u*r| ≤ |u| * (2*M*k) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hr (abs_nonneg _)
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hW h₁)) ?_)
  rw [abs_div,abs_of_pos hs]
  exact div_le_div_of_nonneg_right ha hs.le

end RemovableSingularityLean.IntrinsicFlux
