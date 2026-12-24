/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandKernelAverage
public import RemovableSingularityLean.Weights.BandFractionIntegral
public import RemovableSingularityLean.Weights.BandEdgeIntegrable

/-!
# The active contraction and the edge average

§6. Here the derivative is inside both integrals and the
cutoff is applied at the base point. Differentiating the moving
cutoff and justifying interchange are separate steps.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {s : Finset ℝ} {m k : ℝ → ℝ} {L J θ T d A D : ℝ}
variable {P : Bilin} {Y : ℝ → E3} {y : ℝ} {C : ℝ}
variable {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3}
  {p n : E3 → E3} {a : ℝ → E3 → ℝ} {W : E3 → ℝ}
open InnerProductSpace
variable {F : E3 → E3 → ℝ} {ν : E3} {V Z : ℝ → E3} {ε B : ℝ}

@[expose] noncomputable def bandFractionProfile (s : Finset ℝ) (W : E3 → ℝ)
    (p n : E3 → E3) (a : ℝ → E3 → ℝ) (k : ℝ → ℝ) (θ y : ℝ)
    (u : Bias) (r : ℝ) (z : E3) : ℝ :=
  let w := fun b => bandMass W (p z) (n z) (a b z)
  let t := entryTime 0 (a y z) u
  let σ := (∑ b ∈ s with entryTime 0 (a b z) u < t, w b) + r * w y
  k (-log (σ * t ^ θ)) * (w y / σ)

@[expose] noncomputable def bandActiveContraction (s : Finset ℝ) (W : E3 → ℝ)
    (p n : E3 → E3) (a : ℝ → E3 → ℝ) (k : ℝ → ℝ) (θ T : ℝ)
    (P : Bilin) (x : E3) (u : Bias) : ℝ :=
  ∑ y ∈ s with y ≠ 0 ∧ (entryTime 0 y u : WithTop ℝ) < (T : WithTop ℝ),
    ∫ r in Ioc (0 : ℝ) 1, -P (bandRaise x (bandHeightForm p a x y))
      (bandRaise x (fderiv ℝ (bandFractionProfile s W p n a k θ y u r) x))

theorem band_active_error (hS : embedded_surface S) (hx : 0 < ‖x‖)
    (hf : bandFrame S M δ i x p n s a) (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hreg : bandRegular E3 S (countDomain S M δ i) W)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hd : 0 < d) (hD : 0 < D) (hA : 0 < A)
    (hP : ∀ v w, |P v w| ≤ D * ‖v‖ * ‖w‖)
    (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Icc (L-J) (L+J))
    (hn : ∀ v, 0 ≤ k v) (ht : 0 < T) :
    let m := fun b => bandMass W (p x) (n x) (a b x)
    let Y := fun b => bandRaise x (bandHeightForm p a x b)
    let V := fun b => bandRaise x (bandHitForm S W (bandHit p n a b) x) - θ • bandR S x
    let Q := fun (_ : Bias) (_ b : ℝ) => (toDual ℝ E3).symm (P (Y b))
    (∀ b ∈ s, b ≠ 0 → d * ‖Y b‖ ≤ A) →
    (∀ b ∈ s, d * ‖V b‖ ≤ B) →
    Integrable (bandActiveContraction s W p n a k θ T P x) biasMeasure ∧
      |(∫ u, bandActiveContraction s W p n a k θ T P x u ∂biasMeasure) +
        edgeAverage s m k θ T Q V 0| ≤ (∫ v, |deriv k v|) * (D*A*(B+A)/d^2) := by
  intro m Y V Q hY hV
  have h0 := hf.2.2.2.2.2.2.2.1
  have hm (y) (hy : y ∈ s) : 0 < m y :=
    hw (bandHit p n a y x) (hf.2.2.2.2.2.2.2.2.2.2.2.1 y hy).2.2.2
  let f := fun u => ∑ y ∈ s with y ≠ 0 ∧ (entryTime 0 y u : WithTop ℝ) < (T : WithTop ℝ),
      ∫ q in Ioc 0 (m y), bandKernelTerm s m k θ P Y V y u q
  let e := fun u => ∑ y ∈ s with y ≠ 0 ∧ (entryTime 0 y u : WithTop ℝ) < (T : WithTop ℝ),
      ∫ q in Ioc 0 (m y), edgeIntegrand s m k θ Q V 0 y u q
  have hi (y) (hy : y ∈ s) (hne : y ≠ 0) :=
    band_edge_integrable hm h0 hk.continuous hs hn hy hne θ
      (fun b => (toDual ℝ E3).symm (P (Y b))) V
  have he : Integrable e biasMeasure := by
    refine band_active_integrable (g := fun y u =>
      ∫ q in Ioc 0 (m y), edgeIntegrand s m k θ Q V 0 y u q) T fun y hy hne => ?_
    exact (hi y hy hne).1.integral_prod_left
  obtain ⟨hl,hb⟩ := band_kernel_average hm h0 hθ hθ' hd hD hA hP hY hV hk hs ht
  have heq : bandActiveContraction s W p n a k θ T P x =ᵐ[biasMeasure] f - e := by
    filter_upwards [ae_good_entries s 0 (WithTop.coe_pos.mpr ht)] with u hu
    rw [Pi.sub_apply]
    unfold f e bandActiveContraction
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y h => ?_
    obtain ⟨hy,hne,_⟩ := Finset.mem_filter.mp h
    exact (band_fraction_integral hS hx hf hw hreg hy hne hu.1 θ hk P
      ((band_kernel_integrable hm h0 hk hs hy hne θ P Y V).2 u) ((hi y hy hne).2 u)).2
  refine ⟨(hl.sub he).congr heq.symm,?_⟩
  rw [integral_congr_ae heq, show edgeAverage s m k θ T Q V 0 =
    ∫ u, e u ∂biasMeasure from rfl]
  simp only [Pi.sub_apply]
  rw [integral_sub hl he, sub_add_cancel]
  exact hb

end RemovableSingularityLean.Weights
