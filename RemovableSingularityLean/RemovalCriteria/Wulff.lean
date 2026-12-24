/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Wulff estimates

Implementation lemmas for the proof of `wulff` in §3. They isolate the support
calculation and the passage from a differential inequality to monotonicity.
The construction of the test field and the stationarity test remain separate.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Set AffineMap Matrix WithLp
open scoped RealInnerProductSpace

section Support

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : E → ℝ} {e n : E} {L : E →L[ℝ] ℝ} {m : ℝ}

/-- The one-dimensional supporting-plane argument at a unit normal, §3. -/
private theorem support_slope
    (hc : ConvexOn ℝ univ (fun z => G z - m * ‖z‖))
    (he : ‖e‖ = 1) (hL : HasFDerivAt G L e) (v : E) :
    L v - L e - m * (⟪e, v⟫ - 1) ≤ G v - m * ‖v‖ - (G e - m) := by
  have hd : HasDerivAt (lineMap e v) (v - e) (0 : ℝ) := hasDerivAt_lineMap
  have hG : HasFDerivAt G L (lineMap e v (0 : ℝ)) := by
    rw [lineMap_apply_zero]
    exact hL
  have hn : HasDerivAt (fun t : ℝ => ‖lineMap e v t‖) (⟪e, v⟫ - 1) 0 := by
    have hs := hd.norm_sq.sqrt (by
      rw [lineMap_apply_zero, he, one_pow]
      exact one_ne_zero)
    simpa only [Real.sqrt_sq (norm_nonneg _), lineMap_apply_zero, inner_sub_right,
      real_inner_self_eq_norm_sq, he, one_pow, Real.sqrt_one, mul_one,
      mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
      using hs
  have h := (hc.comp_affineMap (lineMap e v)).le_slope_of_hasDerivAt
    (mem_univ _) (mem_univ _) zero_lt_one
    ((hG.comp_hasDerivAt 0 hd).sub (hn.const_mul m))
  simpa only [map_sub, slope_def_field, Function.comp_apply, lineMap_apply_zero,
    lineMap_apply_one, sub_zero, div_one, he, mul_one] using h

/-- Both signs of the support estimate from the convexity of the shifted integrand.
Only the doubling identity from homogeneity is needed. -/
theorem signed_support_of_convex
    (hc : ConvexOn ℝ univ (fun z => G z - m * ‖z‖))
    (hd : G (e + e) = 2 * G e) (hs : G (-n) = G n)
    (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hL : HasFDerivAt G L e) :
    m * (1 - ⟪e, n⟫) ≤ G n - L n ∧ m * (1 + ⟪e, n⟫) ≤ G n + L n := by
  have h := support_slope hc he hL (e + e)
  rw [map_add, inner_add_right, real_inner_self_eq_norm_sq, he, one_pow, hd,
    ← two_smul ℝ e, norm_smul, he, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  have h₀ : L e ≤ G e := by linarith only [h]
  have h₁ := support_slope hc he hL n
  have h₂ := support_slope hc he hL (-n)
  rw [map_neg, inner_neg_right, hs, norm_neg] at h₂
  rw [hn] at h₁ h₂
  constructor <;> linarith only [h₀, h₁, h₂]

end Support


/-- Explicit common constant in both parts of `slab`. Here `U` bounds the unit
sphere values of the integrand and `m` is the convexity margin. -/
theorem slab_constant {m U : ℝ} (hm : 0 < m) (hmU : m ≤ U) :
    0 < min (m ^ 2 / 2) (m / U) ∧ min (m ^ 2 / 2) (m / U) ≤ 1 := by
  have hU := hm.trans_le hmU
  exact ⟨lt_min (by positivity) (div_pos hm hU),
    (min_le_right _ _).trans ((div_le_one hU).mpr hmU)⟩

private theorem abs_support_le {m z A X : ℝ} (hm : 0 < m)
    (hx : m * (1 - z) ≤ A - X ∧ m * (1 + z) ≤ A + X) :
    |X| ≤ A - m * (1 - |z|) := by
  rw [abs_le']
  constructor
  · linarith only [hx.1, mul_le_mul_of_nonneg_left (le_abs_self z) hm.le]
  · linarith only [hx.2, mul_le_mul_of_nonneg_left (neg_le_abs z) hm.le]

/-- When the two directional derivatives have opposite signs, at least one of
their absolute values has a deficit of `m` (§3). -/
private theorem opposite_sign_deficit {m z A B X Y : ℝ}
    (hx : m * (1 - z) ≤ A - X ∧ m * (1 + z) ≤ A + X)
    (hy : m * (1 - z) ≤ B - Y ∧ m * (1 + z) ≤ B + Y)
    (hxy : X * Y < 0) : |X| ≤ A - m ∨ |Y| ≤ B - m := by
  rcases le_total 0 (m * z) with hz | hz
  · rcases mul_neg_iff.mp hxy with ⟨_, hy'⟩ | ⟨hx', _⟩
    · right
      rw [abs_of_neg hy']
      linarith only [hy.2, hz]
    · left
      rw [abs_of_neg hx']
      linarith only [hx.2, hz]
  · rcases mul_neg_iff.mp hxy with ⟨hx', _⟩ | ⟨_, hy'⟩
    · left
      rw [abs_of_pos hx']
      linarith only [hx.1, hz]
    · right
      rw [abs_of_pos hy']
      linarith only [hy.1, hz]

private theorem slab_algebra {m U z A B X Y : ℝ}
    (hm : 0 < m) (hA : m ≤ A) (hB : m ≤ B) (hAU : A ≤ U) (hBU : B ≤ U)
    (hz : |z| ≤ 1)
    (hx : m * (1 - z) ≤ A - X ∧ m * (1 + z) ≤ A + X)
    (hy : m * (1 - z) ≤ B - Y ∧ m * (1 + z) ≤ B + Y) :
    let c := min (m ^ 2 / 2) (m / U)
    c * (1 - z ^ 2) ≤ A * B - X * Y ∧ A * B - X * Y ≤ (2 - c) * A * B := by
  let c := min (m ^ 2 / 2) (m / U)
  have hU := hm.trans_le (hA.trans hAU)
  have hc : 0 < c ∧ c ≤ 1 := slab_constant hm (hA.trans hAU)
  have ha := hm.le.trans hA
  have hb := hm.le.trans hB
  have hdef := mul_nonneg hm.le (sub_nonneg.mpr hz)
  have hx' := abs_support_le hm hx
  have hx₀ : |X| ≤ A := hx'.trans (sub_le_self _ hdef)
  have hy₀ : |Y| ≤ B := (abs_support_le hm hy).trans (sub_le_self _ hdef)
  constructor
  · have hcross : 1 - z ^ 2 ≤ 2 * (1 - |z|) := by
      linarith only [sq_nonneg (1 - |z|), sq_abs z]
    have hprod : X * Y ≤ (A - m * (1 - |z|)) * B := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul hx' hy₀ (abs_nonneg _) ((abs_nonneg _).trans hx')
    calc
      c * (1 - z ^ 2) ≤ c * (2 * (1 - |z|)) :=
        mul_le_mul_of_nonneg_left hcross hc.1.le
      _ ≤ m ^ 2 / 2 * (2 * (1 - |z|)) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by
          exact mul_nonneg (by norm_num) (sub_nonneg.mpr hz))
      _ = m * (1 - |z|) * m := by ring
      _ ≤ m * (1 - |z|) * B := mul_le_mul_of_nonneg_left hB hdef
      _ ≤ A * B - X * Y := by linarith only [hprod]
  · have hcm : c * U ≤ m := (le_div_iff₀ hU).mp (min_le_right _ _)
    have hDecr : ∀ a : ℝ, a ≤ U → a - m ≤ (1 - c) * a := by
      intro a hau
      linarith only [(mul_le_mul_of_nonneg_left hau hc.1.le).trans hcm]
    have hxy : -(X * Y) ≤ (1 - c) * A * B := by
      by_cases h : X * Y < 0
      · apply (neg_le_abs _).trans
        rw [abs_mul]
        rcases opposite_sign_deficit hx hy h with h | h
        · exact mul_le_mul (h.trans (hDecr A hAU)) hy₀ (abs_nonneg _)
            (mul_nonneg (sub_nonneg.mpr hc.2) ha)
        · rw [show (1 - c) * A * B = A * ((1 - c) * B) by ring]
          exact mul_le_mul hx₀ (h.trans (hDecr B hBU)) (abs_nonneg _) ha
      · exact (neg_nonpos.mpr (le_of_not_gt h)).trans
          (mul_nonneg (mul_nonneg (sub_nonneg.mpr hc.2) ha) hb)
    change A * B - X * Y ≤ (2 - c) * A * B
    linarith only [hxy]


/-- The two inequalities in `slab` (§3) from convexity of the shifted
integrand. The derivatives `Le n` and `Ln e` are the two support pairings. -/
theorem slab_of_shifted_convex
    {G : EuclideanSpace ℝ (Fin 3) → ℝ} {m U : ℝ} (hm : 0 < m)
    (hc : ConvexOn ℝ univ (fun z => G z - m * ‖z‖))
    (heven : ∀ z, G (-z) = G z) (hd : ∀ z, G (z + z) = 2 * G z)
    (hb : ∀ z, ‖z‖ = 1 → m ≤ G z ∧ G z ≤ U)
    {n e : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (he : ‖e‖ = 1)
    {Ln Le : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hLn : HasFDerivAt G Ln n) (hLe : HasFDerivAt G Le e) :
    let c := min (m ^ 2 / 2) (m / U)
    c * ‖toLp 2 (ofLp n ⨯₃ ofLp e)‖ ^ 2 ≤ G n * G e - Le n * Ln e ∧
      G n * G e - Le n * Ln e ≤ (2 - c) * G n * G e := by
  have hp := signed_support_of_convex hc (hd e) (heven n) he hn hLe
  have hq := signed_support_of_convex hc (hd n) (heven e) hn he hLn
  rw [real_inner_comm e n] at hq
  have hz : |⟪e, n⟫| ≤ 1 := by
    simpa only [he, hn, one_mul] using abs_real_inner_le_norm e n
  have hcross : ‖toLp 2 (ofLp n ⨯₃ ofLp e)‖ ^ 2 = 1 - ⟪e, n⟫ ^ 2 := by
    have h : ‖toLp 2 (ofLp n ⨯₃ ofLp e)‖ ^ 2 = ‖n‖ ^ 2 * ‖e‖ ^ 2 - ⟪e, n⟫ ^ 2 := by
      simp_rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, cross_dot_cross, dotProduct_comm (ofLp e) (ofLp n), sq]
    rw [h, hn, he, one_pow, one_mul]
  dsimp only
  rw [hcross]
  exact slab_algebra hm (hb n hn).1 (hb e he).1 (hb n hn).2 (hb e he).2 hz hp hq

/-- §3. Here `B₀` is the frozen value G(0,e), `B` is G(x,e), and
`D` is the difference of products in `slab`. The bound uses δ = c/2. -/
theorem wulff_cutoff_bounds {c ρ A B B₀ D : ℝ}
    (hc₁ : c ≤ 1) (hρ : 0 ≤ ρ) (ha : 0 ≤ A) (hb : 0 < B₀)
    (hratio : B / B₀ ≤ 1 + c / 4) (hd : 0 ≤ D) (hu : D ≤ (2 - c) * A * B) :
    0 ≤ ρ / B₀ * D ∧ ρ / B₀ * D ≤ (2 - c / 2) * ρ * A := by
  have h : (2 - c) * (B / B₀) ≤ 2 - c / 2 := by
    calc
      _ ≤ (2 - c) * (1 + c / 4) := mul_le_mul_of_nonneg_left hratio (by linarith only [hc₁])
      _ ≤ _ := by linarith only [sq_nonneg c]
  refine ⟨mul_nonneg (div_nonneg hρ hb.le) hd, ?_⟩
  calc
    _ ≤ ρ / B₀ * ((2 - c) * A * B) := mul_le_mul_of_nonneg_left hu (div_nonneg hρ hb.le)
    _ = (2 - c) * (B / B₀) * ρ * A := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hρ) ha


/-- Choose σ and the working radius before choosing a cutoff or its mass
function. The number R is a fixed upper bound on the allowed radii. -/
theorem exists_wulff_exponent {δ C R : ℝ} (hδ : 0 < δ) (hδ₂ : δ < 2)
    (hC : 0 ≤ C) (hR : 0 < R) :
    ∃ σ t₀ : ℝ, 1 < σ ∧ σ < 2 ∧ 0 < t₀ ∧ 2 * t₀ ≤ R ∧
      (2 - δ) * σ ≤ 2 - 2 * C * t₀ := by
  let t₀ := min (R / 2) (δ / (4 * (C + 1)))
  have ht : 0 < t₀ := by unfold t₀; positivity
  have ht₁ : t₀ ≤ R / 2 := min_le_left _ _
  have ht₂ : t₀ * (4 * (C + 1)) ≤ δ :=
    (le_div_iff₀ (by positivity : 0 < 4 * (C + 1))).mp (min_le_right _ _)
  exact ⟨1 + δ / 4, t₀, by linarith only [hδ], by linarith only [hδ₂], ht,
    by linarith only [ht₁], by linarith only [ht, ht₂, sq_nonneg δ]⟩

/-- Monotonicity for each truncated mass from the stationarity inequality in
§3. The inequality must still be derived for the geometric mass. -/
theorem monotoneOn_truncated_wulff {σ t₀ C δ : ℝ} (hδ : δ < 2) (hC : 0 ≤ C)
    (hσ : (2 - δ) * σ ≤ 2 - 2 * C * t₀)
    {M M' : ℝ → ℝ} (hM : ∀ t ∈ Ioc 0 (2 * t₀), 0 ≤ M t)
    (hder : ∀ t ∈ Ioc 0 (2 * t₀), HasDerivAt M (M' t) t)
    (hineq : ∀ t ∈ Ioc 0 (2 * t₀), (2 - C * t) * M t ≤ (2 - δ) * t * M' t) :
    MonotoneOn (fun t => t ^ (-σ) * M t) (Ioc 0 (2 * t₀)) := by
  have hd (t : ℝ) (ht : t ∈ Ioc 0 (2 * t₀)) :
      HasDerivAt (fun x => x ^ (-σ) * M x) (t ^ (-σ - 1) * (t * M' t - σ * M t)) t := by
    have hp := Real.hasDerivAt_rpow_const (p := -σ) (Or.inl ht.1.ne')
    convert (hp.mul (hder t ht)) using 1
    rw [Real.rpow_sub_one ht.1.ne']
    have ht' := ht.1.ne'
    field_simp
    ring
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
  intro t ht
  have ht' := interior_subset ht
  apply mul_nonneg (Real.rpow_pos_of_pos ht'.1 _).le
  apply sub_nonneg.mpr
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hδ)).mp
  have hs : (2 - δ) * σ ≤ 2 - C * t := by
    linarith only [hσ, mul_le_mul_of_nonneg_left ht'.2 hC]
  rw [← mul_assoc, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hs (hM t ht')).trans (hineq t ht')


/-- The uniform endpoint estimate in §3. The annular derivative term,
bounded here by `K`, may depend on the fixed outer cutoff. -/
theorem truncated_wulff_endpoint_le {σ t₀ C δ K : ℝ} (ht : 0 < t₀) (hσ : 1 < σ)
    (hδ : δ < 2) (hσC : (2 - δ) * σ ≤ 2 - 2 * C * t₀)
    {M M' : ℝ → ℝ} (hM : ∀ t ∈ Ioc 0 (2 * t₀), 0 ≤ M t)
    (hineq : ∀ t ∈ Ioc 0 (2 * t₀), (2 - C * t) * M t ≤ (2 - δ) * t * M' t)
    (hann : 2 * t₀ * M' (2 * t₀) ≤ K) : M (2 * t₀) ≤ K / σ := by
  have ht' : 2 * t₀ ∈ Ioc 0 (2 * t₀) := ⟨by positivity, le_rfl⟩
  have hs : (2 - δ) * σ ≤ 2 - C * (2 * t₀) := by linarith only [hσC]
  apply (le_div_iff₀ (zero_lt_one.trans hσ)).mpr
  rw [mul_comm]
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hδ)).mp
  rw [← mul_assoc]
  calc
    _ ≤ (2 - C * (2 * t₀)) * M (2 * t₀) :=
      mul_le_mul_of_nonneg_right hs (hM _ ht')
    _ ≤ (2 - δ) * (2 * t₀) * M' (2 * t₀) := hineq _ ht'
    _ ≤ (2 - δ) * K := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hann (sub_nonneg.mpr hδ.le)

open Filter Topology

/-- §3, after convergence of the two cutoff integrals has been justified.
The inner cutoff limit is taken before the outer cutoff limit. -/
theorem monotoneOn_wulff_of_cutoff_limits {σ t₀ C δ : ℝ} (hδ : δ < 2) (hC : 0 ≤ C)
    (hσ : (2 - δ) * σ ≤ 2 - 2 * C * t₀)
    {M M' : ℕ → ℕ → ℝ → ℝ} {Mχ : ℕ → ℝ → ℝ} {E : ℝ → ℝ}
    (hM : ∀ j k t, t ∈ Ioc 0 (2 * t₀) → 0 ≤ M j k t)
    (hder : ∀ j k t, t ∈ Ioc 0 (2 * t₀) → HasDerivAt (M j k) (M' j k t) t)
    (hineq : ∀ j k t, t ∈ Ioc 0 (2 * t₀) →
      (2 - C * t) * M j k t ≤ (2 - δ) * t * M' j k t)
    (hinner : ∀ j t, t ∈ Ioo 0 t₀ → Tendsto (fun k => M j k t) atTop (𝓝 (Mχ j t)))
    (houter : ∀ t ∈ Ioo 0 t₀, Tendsto (fun j => Mχ j t) atTop (𝓝 (E t))) :
    MonotoneOn (fun t => t ^ (-σ) * E t) (Ioo 0 t₀) := by
  intro a ha b hb hab
  have ha' : a ∈ Ioc 0 (2 * t₀) := ⟨ha.1, by linarith only [ha.1, ha.2]⟩
  have hb' : b ∈ Ioc 0 (2 * t₀) := ⟨hb.1, by linarith only [hb.1, hb.2]⟩
  refine le_of_tendsto_of_tendsto' ((houter a ha).const_mul (a ^ (-σ)))
    ((houter b hb).const_mul (b ^ (-σ))) fun j => ?_
  refine le_of_tendsto_of_tendsto' ((hinner j a ha).const_mul (a ^ (-σ)))
    ((hinner j b hb).const_mul (b ^ (-σ))) fun k => ?_
  exact monotoneOn_truncated_wulff hδ hC hσ (hM j k) (hder j k) (hineq j k) ha' hb' hab

end RemovableSingularityLean.RemovalCriteria
