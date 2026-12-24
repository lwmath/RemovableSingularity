/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCover
public import RemovableSingularityLean.IntrinsicFlux.FluxParams
import RemovableSingularityLean.IntrinsicFlux.FluxCore
import Mathlib.Tactic.NormNum

/-!
# The full minimizing fan image lies outside all closed cores

§5. The radial parameter puts the point
past its own core. Membership in another core would force that other
center to be the unique minimizer, even at a terminal parameter.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature

local notation "Q" => ℝ × ℝ
local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

theorem flux_image_exterior {S P : Set E3} {p : E3} {d k δ : ℝ} {A : Q → E3 × E3}
    (hs : embedded_surface S) (hPS : P ⊆ S) (hp : p ∈ P) (hd : 0 < d) (hk : 0 < k)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q)
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d))) (h0 : ∀ θ, (A (0,θ)).1 = p) :
    (fun q => (A q).1) '' fluxParams S P d k p A ⊆ fluxOmega S P d k := by
  rintro _ ⟨q,hq,rfl⟩
  have hl (z : E3) : 0 ≤ k * R S d z / 20 :=
    div_nonneg (mul_nonneg hk.le ENNReal.toReal_nonneg) (by norm_num)
  have ht := (hl p).trans_lt hq.1.1.1
  have hD := flux_params_distance hs hPS hp hk hδ hA h0 hq
  have he : fluxEnvelope S P d k (A q).1 = fluxCost S d k p (A q).1 := by
    have hf : fluxEnvelope S P d k (A q).1 < ⊤ :=
      (iInf₂_le p hp).trans_lt (ENNReal.add_lt_top.mpr
        ⟨ENNReal.ofReal_lt_top, hD.trans_lt ENNReal.ofReal_lt_top⟩)
    rw [fluxCost, hD, ← ENNReal.ofReal_add (hl p) ht.le, ← hq.2]
    exact (ENNReal.ofReal_toReal hf.ne).symm
  refine ⟨(hA q.1 ⟨(neg_lt_zero.mpr hδ).trans ht, hq.1.1.2⟩ q.2).1.1, ?_⟩
  intro z hz
  rcases eq_or_ne z p with rfl | hne
  · exact ((ENNReal.ofReal_lt_ofReal_iff ht).mpr hq.1.1.1).trans_eq hD.symm
  by_contra! h
  have h' := h.trans (ENNReal.ofReal_le_ofReal (show k * R S d z / 20 ≤
      2 * (k * R S d z / 20) by rw [two_mul]; exact le_add_of_nonneg_right (hl z)))
  obtain ⟨hz',hu⟩ := flux_core_unique hs hPS hd hk hsep hz h'
  exact (hu p hp hne.symm).ne (hz'.symm.trans he)

end RemovableSingularityLean.IntrinsicFlux
