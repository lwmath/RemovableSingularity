/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The sliding comparison at a puncture

§3. Translate the starting parameter to zero and change its
sign for the lower comparison. Rather than differentiating the maximum,
maximize the parameter over all nonnegative contacts in the closed window.
-/

public section

open Set Filter
open scoped Topology

namespace RemovableSingularityLean.RemovalCriteria

variable {X : Type*} [TopologicalSpace X] {V : Set X} {p : X} {T : ℝ}

/-- The last parameter for which the perturbed leaf is nonnegative
somewhere gives a zero local maximum inside the piece. Its boundary away
from the puncture and the puncture itself are excluded separately. -/
theorem interior_contact {F : ℝ × X → ℝ} (hT : 0 < T)
    (ho : IsOpen V) (hc : IsCompact (closure V))
    (hf : ContinuousOn F (Icc 0 T ×ˢ closure V))
    (hstart : ∃ z ∈ V, 0 < F (0, z))
    (hend : ∀ z ∈ closure V, F (T, z) < 0)
    (hp : ∀ t ∈ Ioc 0 T, F (t, p) < 0)
    (hb : ∀ z ∈ frontier V, z ≠ p → ∀ t ∈ Icc 0 T, F (t, z) < 0) :
    ∃ t ∈ Ioo 0 T, ∃ z ∈ V, F (t, z) = 0 ∧ IsLocalMax (fun x => F (t, x)) z := by
  let A := F ⁻¹' Ici 0 ∩ (Icc 0 T ×ˢ closure V)
  have ha : IsCompact A := by
    obtain ⟨C, hC, he⟩ := continuousOn_iff_isClosed.mp hf _ (isClosed_Ici (a := 0))
    unfold A
    rw [he]
    exact (isCompact_Icc.prod hc).inter_left hC
  have move {s : ℝ} {z : X} (hs : s ∈ Ico 0 T) (hz : z ∈ closure V)
      (hpos : 0 < F (s, z)) : ∃ t, (t, z) ∈ A ∧ s < t := by
    have hlim : Tendsto (fun t => (t, z)) (𝓝[>] s) (𝓝[Icc 0 T ×ˢ closure V] (s, z)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨((continuous_id.prodMk (continuous_const (y := z))).tendsto s).mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs.2)]
        with t ht ht'
      exact ⟨⟨hs.1.trans (le_of_lt ht), le_of_lt ht'⟩, hz⟩
    obtain ⟨t, hlt, hmem, hval⟩ := (eventually_mem_nhdsWithin.and
      ((tendsto_nhdsWithin_iff.mp hlim).2.and (((hf (s, z) ⟨⟨hs.1, hs.2.le⟩, hz⟩).tendsto.comp
        hlim).eventually_const_lt hpos))).exists
    exact ⟨t, ⟨le_of_lt hval, hmem⟩, hlt⟩
  obtain ⟨z₀, hz₀, hzpos⟩ := hstart
  obtain ⟨s, hs, hspos⟩ := move ⟨le_rfl, hT⟩ (subset_closure hz₀) hzpos
  obtain ⟨⟨t, z⟩, htz, hmax⟩ := ha.exists_isMaxOn ⟨_, hs⟩ continuous_fst.continuousOn
  have ht : 0 < t := hspos.trans_le (hmax hs)
  have hz : z ∈ closure V := htz.2.2
  have hnon : 0 ≤ F (t, z) := htz.1
  have htT : t < T := lt_of_le_of_ne htz.2.1.2 fun he => by
    rw [he] at hnon
    exact (hend z hz).not_ge hnon
  have hzp : z ≠ p := by
    rintro rfl
    exact (hp t ⟨ht, htT.le⟩).not_ge hnon
  have hzv : z ∈ V := by
    by_contra hv
    have hfr : z ∈ frontier V := by rw [frontier, ho.interior_eq]; exact ⟨hz, hv⟩
    exact (hb z hfr hzp t ⟨ht.le, htT.le⟩).not_ge hnon
  have hle (x) (hx : x ∈ closure V) : F (t, x) ≤ 0 := by
    apply le_of_not_gt
    intro h
    obtain ⟨b, hb', hb''⟩ := move ⟨ht.le, htT⟩ hx h
    exact hb''.not_ge (hmax hb')
  have he := le_antisymm (hle z hz) hnon
  exact ⟨t, ⟨ht, htT⟩, z, hzv, he, Filter.eventually_of_mem (ho.mem_nhds hzv)
    fun x hx => (hle x (subset_closure hx)).trans he.ge⟩

/-- At a zero maximum of the perturbed leaf, D denotes the signed
defining function, g its tangential gradient norm and L and R the
P-traces for D and the radial power. This is the strict contradiction
with the second derivative test in §3. -/
theorem positive_trace_at_contact {ε r τ c η D g L R : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hr₁ : r ≤ 1) (hτ : τ < 1)
    (hη : 0 ≤ η) (hc : 2 * η < c)
    (hzero : D + ε * r ^ τ = 0) (hg : g ≤ ε * τ * r ^ (τ - 1))
    (hbar : |L| ≤ η * (g + |D|)) (hrad : c * r ^ (τ - 2) ≤ R) :
    0 < L + ε * R := by
  have hd : |D| = ε * r ^ τ := by
    rw [eq_neg_of_add_eq_zero_left hzero, abs_neg, abs_of_nonneg
      (mul_nonneg hε.le (Real.rpow_nonneg hr.le _))]
  have h₁ : g ≤ ε * r ^ (τ - 2) := by
    refine hg.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hε.le hτ.le) (Real.rpow_nonneg hr.le _) |>.trans ?_)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by linarith)) hε.le
  have h₂ : ε * r ^ τ ≤ ε * r ^ (τ - 2) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by linarith)) hε.le
  rw [hd] at hbar
  have hl := (neg_le_abs _).trans (hbar.trans
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hη))
  have hs := mul_lt_mul_of_pos_right hc (mul_pos hε (Real.rpow_pos_of_pos hr (τ - 2)))
  linarith only [hl, hs, mul_le_mul_of_nonneg_left hrad hε.le]

/-- Linear vanishing at p is dominated by any positive multiple of
r^τ on a sufficiently small punctured neighborhood. -/
theorem perturbed_positive_near_puncture {D r : X → ℝ} {τ ε L : ℝ}
    (hp : p ∈ closure V) (hr : ContinuousAt r p) (h0 : r p = 0)
    (hpos : ∀ z ∈ V, 0 < r z) (hτ : τ < 1) (hε : 0 < ε)
    (hD : ∀ z ∈ V, -(L * r z) ≤ D z) :
    ∃ z ∈ V, 0 < D z + ε * r z ^ τ := by
  have hh : ContinuousAt (fun z => L * (r z ^ (1 - τ))) p :=
    continuousAt_const.mul (hr.rpow_const (.inr (sub_nonneg.mpr hτ.le)))
  have hlt : L * (r p ^ (1 - τ)) < ε := by
    rw [h0, Real.zero_rpow (sub_pos.mpr hτ).ne', mul_zero]
    exact hε
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.mp hp _ (hh.eventually_lt_const hlt)
  have he := mul_lt_mul_of_pos_right hz (Real.rpow_pos_of_pos (hpos z hz') τ)
  change L * r z ^ (1 - τ) * r z ^ τ < ε * r z ^ τ at he
  rw [mul_assoc, ← Real.rpow_add (hpos z hz'), sub_add_cancel, Real.rpow_one] at he
  exact ⟨z, hz', by linarith only [he, hD z hz']⟩

/-- Lower half of slideleaf in the form used for the negative-side
components in §3. Take D(s,z) = -ℓ_{-s}(z) in normalized coordinates.
The other sign uses -u and D(s,z) = ℓ_s(z). The two trace inequalities
and the differential test at a local maximum are explicit geometric inputs.
No compactness or connectedness of V is assumed. -/
theorem sliding_boundary_value
    {D : ℝ × X → ℝ} {u r : X → ℝ} {g L : ℝ → X → ℝ} {R : X → ℝ}
    {τ η c m b A : ℝ}
    (ho : IsOpen V) (hc : IsCompact (closure V)) (hp : p ∈ closure V)
    (hr : Continuous r) (h0 : r p = 0)
    (hrb : ∀ z ∈ closure V, r z ∈ Icc (0 : ℝ) 1) (hrp : ∀ z ∈ V, 0 < r z)
    (hT : 0 < T) (hτ : 0 < τ) (hτ' : τ < 1) (hm : 0 < m) (hb : 0 < b)
    (hη : 0 ≤ η) (hsmall : 2 * η < c)
    (hD : ContinuousOn D (Icc 0 T ×ˢ closure V))
    (hlin : ∀ z ∈ V, -(A * r z) ≤ D (0, z))
    (hdec : ∀ z ∈ closure V, ∀ s ∈ Icc 0 T, D (s, z) ≤ D (0, z))
    (hinit : ∀ z ∈ frontier V, z ≠ p → 0 < u z → D (0, z) ≤ -(m * u z))
    (hend : ∀ z ∈ closure V, D (T, z) ≤ -b)
    (horigin : ∀ s ∈ Ioc 0 T, D (s, p) < 0)
    (hbar : ∀ s ∈ Ioo 0 T, ∀ z ∈ V, |L s z| ≤ η * (g s z + |D (s, z)|))
    (hrad : ∀ z ∈ V, c * r z ^ (τ - 2) ≤ R z)
    (htest : ∀ ε : ℝ, 0 < ε → ∀ s ∈ Ioo 0 T, ∀ z ∈ V,
      IsLocalMax (fun x => D (s, x) + ε * r x ^ τ) z →
        g s z ≤ ε * τ * r z ^ (τ - 1) ∧ L s z + ε * R z ≤ 0) :
    ∀ a : ℝ, 0 < a → ∃ z ∈ frontier V, z ≠ p ∧ u z < a := by
  intro a ha
  by_contra h
  obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min hb (mul_pos hm ha))
  let F : ℝ × X → ℝ := fun z => D z + ε * r z.2 ^ τ
  have hf : ContinuousOn F (Icc 0 T ×ˢ closure V) :=
    hD.add (continuous_const.mul
      ((hr.comp continuous_snd).rpow_const (fun _ => .inr hτ.le))).continuousOn
  have hpert (z) (hz : z ∈ closure V) : ε * r z ^ τ ≤ ε :=
    mul_le_of_le_one_right hε.le (Real.rpow_le_one (hrb z hz).1 (hrb z hz).2 hτ.le)
  have he (z) (hz : z ∈ closure V) : F (T, z) < 0 := by
    dsimp [F]
    linarith only [hend z hz, hpert z hz, (lt_min_iff.mp hε').1]
  have hpun (s) (hs : s ∈ Ioc 0 T) : F (s, p) < 0 := by
    simpa only [F, h0, Real.zero_rpow hτ.ne', mul_zero, add_zero] using horigin s hs
  have hfr (z) (hz : z ∈ frontier V) (hne : z ≠ p) (s) (hs : s ∈ Icc 0 T) :
      F (s, z) < 0 := by
    have hau : a ≤ u z := le_of_not_gt fun hu => h ⟨z, hz, hne, hu⟩
    have hneg := (hdec z hz.1 s hs).trans (hinit z hz hne (ha.trans_le hau))
    dsimp [F]
    linarith only [hneg, hpert z hz.1, (lt_min_iff.mp hε').2,
      mul_le_mul_of_nonneg_left hau hm.le]
  have hstart := perturbed_positive_near_puncture (D := fun z => D (0, z))
    hp hr.continuousAt h0 hrp hτ' hε hlin
  obtain ⟨s, hs, z, hz, hzero, hmax⟩ := interior_contact hT ho hc hf hstart he hpun hfr
  obtain ⟨hg, hnon⟩ := htest ε hε s hs z hz hmax
  exact hnon.not_gt (positive_trace_at_contact hε (hrp z hz)
    (hrb z (subset_closure hz)).2 hτ' hη hsmall hzero hg (hbar s hs z hz) (hrad z hz))

end RemovableSingularityLean.RemovalCriteria
