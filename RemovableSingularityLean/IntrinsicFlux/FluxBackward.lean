/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowFamily
import Mathlib.Tactic.Linarith

/-!
# Backward uniqueness at a common endpoint

§5. Synchronize two ambient geodesics by their arrival times,
retaining open domains on both sides of the shorter closed segment.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

variable {S U : Set E3} {γ β V W : ℝ → E3} {a b d₁ d₂ r₁ r₂ : ℝ}

theorem flux_backward (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hγ : ∀ t ∈ Ioo (-d₁) r₁, MassUnitAt S γ V t)
    (hβ : ∀ t ∈ Ioo (-d₂) r₂, MassUnitAt S β W t)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (ha : a ∈ Ico 0 r₁) (hb : b ∈ Ico 0 r₂)
    (hx : γ a = β b) (hv : V a = W b) :
    ∀ t ∈ Icc 0 a, 0 ≤ t - (a - b) →
      γ t = β (t - (a - b)) ∧ V t = W (t - (a - b)) := by
  let I := Ioo (max (-d₁) (-d₂ + (a - b))) (min r₁ (r₂ + (a - b)))
  have ht (t : ℝ) (ht : t ∈ Icc 0 a) (ht' : 0 ≤ t - (a - b)) : t ∈ I := by
    refine ⟨max_lt (by linarith only [ht.1,hd₁]) ?_,lt_min (ht.2.trans_lt ha.2) ?_⟩
    · linarith only [ht',hd₂]
    · linarith only [hb.2,ht.2]
  have h1 (t : ℝ) (h : t ∈ I) := hγ t
    ⟨(max_lt_iff.mp h.1).1,(lt_min_iff.mp h.2).1⟩
  have h2 (t : ℝ) (h : t ∈ I) :
      MassUnitAt S (fun s => β (s - (a - b))) (fun s => W (s - (a - b))) t :=
    MassUnitAt.shift (hβ _ ⟨lt_sub_iff_add_lt.mpr (max_lt_iff.mp h.1).2,
      sub_lt_iff_lt_add.mpr (lt_min_iff.mp h.2).2⟩)
  have he : a - (a - b) = b := by ring
  have haI := ht a (right_mem_Icc.mpr ha.1) (he.symm ▸ hb.1)
  have hu := mass_unit_unique hs hp ho isOpen_Ioo isPreconnected_Ioo h1 h2 haI
    (by simpa only [he] using hx) (by simpa only [he] using hv)
  exact fun t h h' => hu t (ht t h h')

end RemovableSingularityLean.IntrinsicFlux
