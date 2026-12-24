/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxFan
import RemovableSingularityLean.LocalGeometry.MinDistanceSubpath
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Initial intervals of shifted minimizing rays

§5. Equality at the endpoint forces the traveled length
to equal the intrinsic distance. Every prefix realizes distance,
and the same center minimizes the shifted cost along the prefix.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

theorem flux_prefix {S P : Set E3} {p : E3} {d k δ T θ : ℝ} {A : ℝ × ℝ → E3 × E3}
    (hs : embedded_surface S) (hPS : P ⊆ S) (hp : p ∈ P) (hk : 0 < k) (hδ : 0 < δ)
    (hA : MassFlowOn S A (Ioo (-δ) (2 * d))) (hT : T ∈ Ico 0 (2 * d))
    (h0 : (A (0, θ)).1 = p)
    (he : fluxEnvelope S P d k (A (T, θ)).1 = E (k * R S d p / 20 + T)) :
    let γ := fun t => (A (t, θ)).1
    ∀ t ∈ Icc 0 T, D S p (γ t) = E t ∧
      fluxRadius S P d k (γ t) = k * R S d p / 20 + t ∧
      fluxEnvelope S P d k (γ t) = fluxCost S d k p (γ t) := by
  intro γ
  change γ 0 = p at h0
  change fluxEnvelope S P d k (γ T) = _ at he
  have hd : 0 < d := by linarith only [hT.1, hT.2]
  have hr := cappedRadius_pos hs hd (hPS hp)
  have hl : 0 ≤ k * R S d p / 20 := by positivity
  have hseg : Icc 0 T ⊆ Ioo (-δ) (2 * d) :=
    fun _ h => ⟨(neg_lt_zero.mpr hδ).trans_le h.1, h.2.trans_lt hT.2⟩
  have hm : MapsTo γ (Icc 0 T) S := fun t ht => (hA t (hseg ht) θ).1.1
  have hlip : LipschitzOnWith 1 γ (Icc 0 T) := by
    refine (convex_Icc 0 T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun t => (A (t, θ)).2)
      (fun t ht => (hA t (hseg ht) θ).1.2.2.1.hasDerivWithinAt) ?_
    intro t ht
    change ‖(A (t, θ)).2‖ ≤ 1
    exact (hA t (hseg ht) θ).1.2.1.le
  have hD : D S p (γ T) = E T := by
    refine le_antisymm ?_ ((ENNReal.add_le_add_iff_left
      (a := E (k * R S d p / 20)) ENNReal.ofReal_ne_top).mp ?_)
    · simpa only [h0, sub_zero] using intrinsicEDist_interval_le hm hlip le_rfl hT.1 le_rfl
    rw [← ENNReal.ofReal_add hl hT.1, ← he]
    exact iInf₂_le p hp
  have hmin : fluxEnvelope S P d k (γ T) = fluxCost S d k p (γ T) := by
    rw [he, fluxCost, hD, ENNReal.ofReal_add hl hT.1]
  have hi {a b : ℝ} := intrinsicEDist_interval_eq (a := a) (b := b) hm hlip (by rwa [h0])
  intro t ht
  have htD := hi le_rfl ht.1 ht.2
  rw [h0, sub_zero] at htD
  have heq : D S p (γ t) + D S (γ t) (γ T) = D S p (γ T) := by
    rw [htD, hi ht.1 ht.2 le_rfl, hD, ← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2),
      add_sub_cancel]
  have h := (flux_segment hp (hD.trans_lt ENNReal.ofReal_lt_top) heq hmin).1
  exact ⟨htD, flux_length hd hk hs (hPS hp) h ht.1 htD, h⟩

end RemovableSingularityLean.IntrinsicFlux
