/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhitePlane
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A short chord with small tangential components

§3. A pair of samples near the same point on the rescaled sphere
may lie on different sheets. Minimizing distance with penalties for
position and tilt yields either a common point or a chord almost normal
to the surface at both endpoints.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Set NormedSpace FiniteGenus LocalGeometry
open scoped RealInnerProductSpace

variable {S : Set E3} {r ε : ℝ} {w n m x y : E3}

private theorem chord_deriv {v : E3} {γ : ℝ → E3} (hne : x ≠ y)
    (he : γ 0 = x) (hd : HasDerivAt γ v 0) :
    HasDerivAt (fun t => r * ‖γ t - y‖ + ‖γ t - r • w‖ ^ 2)
      ⟪r • normalize (x - y) + (2 : ℝ) • (x - r • w), v⟫ 0 := by
  have hd' := (hd.sub_const y).norm_sq.sqrt (by
    rw [he]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
  simp only [Real.sqrt_sq (norm_nonneg _), he, mul_div_mul_left _ _ (two_ne_zero' ℝ)] at hd'
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    NormedSpace.normalize, real_inner_smul_left, ← div_eq_inv_mul]
  have h := (hd'.const_mul r).add (hd.sub_const (r • w)).norm_sq
  simp only [he] at h
  exact h

private theorem chord_endpoint (hs : embedded_surface S) (hx : x ∈ S)
    (hr : 0 < r) (hε : 0 < ε) (hn : ‖n‖ = 1) (hne : x ≠ y)
    (hc : r * gapBaseCurvature S x ≤ ε) (hd : ‖x - r • w‖ ≤ r * ε)
    (hmin : IsLocalMinOn (fun z => r * ‖z - y‖ + ‖z - r • w‖ ^ 2 +
      r ^ 2 * ‖surfaceProjection hs z n‖ ^ 2) S x) :
    ‖surfaceProjection hs x (normalize (x - y))‖ ≤ 5 * ε := by
  let u := normalize (x - y)
  let a := x - r • w
  have hv := white_tilt_first_variation hs hx hn (sq_nonneg r)
    (w := r • u + (2 : ℝ) • a) (F := fun z => r * ‖z - y‖ + ‖z - r • w‖ ^ 2)
    (fun _ he ht => chord_deriv hne he ht) hmin
  rw [map_add, map_smul, map_smul] at hv
  have ha : ‖surfaceProjection hs x a‖ ≤ r * ε := by
    obtain ⟨f, hf⟩ := hs _ hx
    rw [surfaceProjection_of_equation hs hx hf]
    exact ((fderiv ℝ f x).ker.norm_starProjection_apply_le _).trans hd
  have hv' := norm_le_add_norm_add (r • surfaceProjection hs x u)
    ((2 : ℝ) • surfaceProjection hs x a)
  rw [norm_smul_of_nonneg hr.le, norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hv'
  apply le_of_mul_le_mul_left _ hr
  change r * ‖surfaceProjection hs x u‖ ≤ _
  linarith only [hv', hv, ha, mul_le_mul_of_nonneg_left hc hr.le, mul_pos hr hε]

private theorem chord_local_min (hs : embedded_surface S)
    (hr : 0 < r) (hsmall : ε < 1 / 4) (hw : ‖w‖ = 1) (hd : ‖x - r • w‖ ≤ r * ε)
    (hmin : ∀ z ∈ S, ‖z‖ ∈ Icc (r / 2) (2 * r) →
      r * ‖x - y‖ + ‖x - r • w‖ ^ 2 + r ^ 2 * ‖surfaceProjection hs x n‖ ^ 2 ≤
      r * ‖z - y‖ + ‖z - r • w‖ ^ 2 + r ^ 2 * ‖surfaceProjection hs z n‖ ^ 2) :
    IsLocalMinOn (fun z => r * ‖z - y‖ + ‖z - r • w‖ ^ 2 +
      r ^ 2 * ‖surfaceProjection hs z n‖ ^ 2) S x := by
  have hab := (abs_norm_sub_norm_le x (r • w)).trans hd
  rw [norm_smul_of_nonneg hr.le, hw, mul_one, abs_le] at hab
  have hu := mul_lt_mul_of_pos_left hsmall hr
  have hI : Icc (r / 2) (2 * r) ∈ 𝓝 ‖x‖ :=
    Icc_mem_nhds (by linarith only [hr, hu, hab.1]) (by linarith only [hr, hu, hab.2])
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (continuous_norm.continuousAt.preimage_mem_nhds hI)]
    with z hz hI'
  exact hmin z hz hI'

private noncomputable def chordPenalty (hs : embedded_surface S) (r : ℝ) (w n x : E3) : ℝ :=
  ‖x - r • w‖ ^ 2 + r ^ 2 * ‖surfaceProjection hs x n‖ ^ 2

private theorem chord_trial (hs : embedded_surface S) (hr : 0 < r)
    (hε : 0 < ε) (hsmall : ε < 1 / 4) (hx : ‖r⁻¹ • x - w‖ ≤ ε ^ 2 / 10)
    (ht : ‖surfaceProjection hs x n‖ ≤ ε ^ 2 / 10) :
    ‖x - r • w‖ ≤ r * (ε ^ 2 / 10) ∧ chordPenalty hs r w n x ≤ (r * ε) ^ 2 / 10 := by
  have hd : ‖x - r • w‖ ≤ r * (ε ^ 2 / 10) := by
    have h := mul_le_mul_of_nonneg_left hx hr.le
    rw [← norm_smul_of_nonneg hr.le, smul_sub, smul_inv_smul₀ hr.ne'] at h
    exact h
  refine ⟨hd, ?_⟩
  have he : ε ^ 2 / 10 ≤ ε / 10 := by nlinarith only [hε, hsmall]
  have h₁ := pow_le_pow_left₀ (norm_nonneg _)
    (hd.trans (mul_le_mul_of_nonneg_left he hr.le)) 2
  have h₂ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (ht.trans he) 2) (sq_nonneg r)
  unfold chordPenalty
  linarith only [h₁, h₂, sq_nonneg (r * ε)]

private theorem chord_bounds (hs : embedded_surface S) (hr : 0 < r) (hε : 0 < ε)
    (h : chordPenalty hs r w n x ≤ (r * ε) ^ 2) :
    ‖x - r • w‖ ≤ r * ε ∧ ‖surfaceProjection hs x n‖ ≤ ε := by
  unfold chordPenalty at h
  refine ⟨le_of_sq_le_sq
    ((le_add_of_nonneg_right (mul_nonneg (sq_nonneg r) (sq_nonneg _))).trans h)
    (mul_pos hr hε).le, ?_⟩
  apply le_of_sq_le_sq _ hε.le
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  rw [mul_pow] at h
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans h

private theorem chord_minimum (hs : embedded_surface S)
    (hcont : ∀ a : E3, ContinuousOn (fun z => surfaceProjection hs z a) S)
    (r : ℝ) (w n m : E3) {K : Set E3} (hc : IsCompact K) (hK : K ⊆ S)
    (hne : K.Nonempty) :
    ∃ x ∈ K, ∃ y ∈ K, ∀ a ∈ K, ∀ b ∈ K,
      r * ‖x - y‖ + chordPenalty hs r w n x + chordPenalty hs r w m y ≤
      r * ‖a - b‖ + chordPenalty hs r w n a + chordPenalty hs r w m b := by
  have hp (v : E3) : ContinuousOn (chordPenalty hs r w v) K := by
    exact ((continuousOn_id.sub continuousOn_const).norm.pow 2).add
      (continuousOn_const.mul (((hcont v).mono hK).norm.pow 2))
  let F (z : E3 × E3) :=
    r * ‖z.1 - z.2‖ + chordPenalty hs r w n z.1 + chordPenalty hs r w m z.2
  have hf : ContinuousOn F (K ×ˢ K) := by
    exact ((continuousOn_const.mul (continuousOn_fst.sub continuousOn_snd).norm).add
      ((hp n).comp (continuousOn_fst (s := K ×ˢ K)) (fun _ hz => hz.1))).add
      ((hp m).comp (continuousOn_snd (s := K ×ˢ K)) (fun _ hz => hz.2))
  obtain ⟨⟨x, y⟩, hxy, hmin⟩ := (hc.prod hc).exists_isMinOn (hne.prod hne) hf
  exact ⟨x, hxy.1, y, hxy.2, fun a ha b hb => isMinOn_iff.mp hmin (a, b) ⟨ha, hb⟩⟩

/-- Two nearby samples with small tilts determine points with controlled
tilts and a common approximate normal, unless the points coincide. -/
theorem white_penalized_chord {x₀ y₀ : E3} (hs : embedded_surface S)
    (hcont : ∀ a : E3, ContinuousOn (fun z => surfaceProjection hs z a) S)
    (hr : 0 < r) (hε : 0 < ε) (hsmall : ε < 1 / 4)
    (hw : ‖w‖ = 1) (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) :
    let K := {z ∈ S | ‖z‖ ∈ Icc (r / 2) (2 * r)}
    IsCompact K → (∀ z ∈ K, r * gapBaseCurvature S z ≤ ε) →
    x₀ ∈ K → y₀ ∈ K → ‖r⁻¹ • x₀ - w‖ ≤ ε ^ 2 / 10 → ‖r⁻¹ • y₀ - w‖ ≤ ε ^ 2 / 10 →
    ‖surfaceProjection hs x₀ n‖ ≤ ε ^ 2 / 10 → ‖surfaceProjection hs y₀ m‖ ≤ ε ^ 2 / 10 →
    ∃ x ∈ K, ∃ y ∈ K, ‖surfaceProjection hs x n‖ ≤ ε ∧ ‖surfaceProjection hs y m‖ ≤ ε ∧
      (x = y ∨ ∃ u : E3, ‖u‖ = 1 ∧ ‖surfaceProjection hs x u‖ ≤ 5 * ε ∧
        ‖surfaceProjection hs y u‖ ≤ 5 * ε) := by
  intro K hc hcurv hx₀ hy₀ hdx₀ hdy₀ hnx₀ hmy₀
  obtain ⟨x, hx, y, hy, hmin⟩ :=
    chord_minimum hs hcont r w n m hc (fun _ hz => hz.1) ⟨x₀, hx₀⟩
  have hb : r * ‖x - y‖ + chordPenalty hs r w n x + chordPenalty hs r w m y ≤
      (r * ε) ^ 2 := by
    obtain ⟨hdx, htx⟩ := chord_trial hs hr hε hsmall hdx₀ hnx₀
    obtain ⟨hdy, hty⟩ := chord_trial hs hr hε hsmall hdy₀ hmy₀
    have hd := norm_sub_le_norm_sub_add_norm_sub x₀ (r • w) y₀
    rw [norm_sub_rev (r • w) y₀] at hd
    have ht := mul_le_mul_of_nonneg_left (hd.trans (add_le_add hdx hdy)) hr.le
    refine (hmin x₀ hx₀ y₀ hy₀).trans ?_
    linarith only [ht, htx, hty, sq_nonneg (r * ε)]
  have hp (v z : E3) : 0 ≤ chordPenalty hs r w v z :=
    add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hd := mul_nonneg hr.le (norm_nonneg (x - y))
  obtain ⟨hdx, htx⟩ := chord_bounds hs hr hε (w := w) (n := n) (x := x)
    (by linarith only [hb, hd, hp m y])
  obtain ⟨hdy, hty⟩ := chord_bounds hs hr hε (w := w) (n := m) (x := y)
    (by linarith only [hb, hd, hp n x])
  refine ⟨x, hx, y, hy, htx, hty, ?_⟩
  by_cases hne : x = y
  · exact Or.inl hne
  refine Or.inr ⟨normalize (x - y), norm_normalize (sub_ne_zero.mpr hne), ?_, ?_⟩
  · apply chord_endpoint hs hx.1 hr hε hn hne (hcurv x hx) hdx
    apply chord_local_min hs hr hsmall hw hdx
    intro z hz hz'
    have h := le_of_add_le_add_right (hmin z ⟨hz, hz'⟩ y hy)
    simpa only [chordPenalty, add_assoc] using h
  · rw [← neg_sub y x, normalize_neg, map_neg, norm_neg]
    apply chord_endpoint hs hy.1 hr hε hm (Ne.symm hne) (hcurv y hy) hdy
    apply chord_local_min hs hr hsmall hw hdy
    intro z hz hz'
    have h := hmin x hx z ⟨hz, hz'⟩
    rw [add_right_comm, add_right_comm (r * ‖x - z‖), norm_sub_rev x y, norm_sub_rev x z] at h
    simpa only [chordPenalty, add_assoc] using le_of_add_le_add_right h

end RemovableSingularityLean.RemovalCriteria
