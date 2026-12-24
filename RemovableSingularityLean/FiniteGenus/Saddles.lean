/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counting saddles in the finite-genus argument

Internal lemmas for the proof of `topthm`, §3. The geometric construction
of compact subsurfaces, the boundary transversality argument, Poincaré–Hopf and
the application of the area formula still require separate proofs.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

/-- §3. Gluing along each of the `edges` circles removes two boundaries
and preserves the Euler characteristic. The component count allows disconnected
glued subsurfaces. Isolated vertices can be left out on both sides. -/
theorem cycle_rank_le_genus_of_gluing
    {vertices edges components beforeGenus afterGenus beforeBoundary afterBoundary g₀ : ℕ}
    (hboundary : beforeBoundary = afterBoundary + 2 * edges)
    (heuler : 2 * (vertices : ℤ) - 2 * beforeGenus - beforeBoundary =
      2 * (components : ℤ) - 2 * afterGenus - afterBoundary)
    (hgenus : afterGenus ≤ g₀) :
    (edges : ℤ) - vertices + components ≤ g₀ := by
  omega

/-- §3. In tangential and outward coordinates a normalized field interpolates
to the outward vector. The collar has a zero exactly halfway above an inward normal. -/
theorem collar_zero_iff {t n a : ℝ} (hunit : t ^ 2 + n ^ 2 = 1) :
    ((1 - a) * t = 0 ∧ (1 - a) * n + a = 0) ↔
      (t = 0 ∧ n = -1 ∧ a = 1 / 2) := by
  constructor
  · rintro ⟨ht, hn⟩
    rcases mul_eq_zero.mp ht with ha | ht
    · rw [ha, zero_mul] at hn
      linarith
    have hsign : (n - 1) * (n + 1) = 0 := by
      rw [ht] at hunit
      linarith only [hunit]
    rcases mul_eq_zero.mp hsign with hp | hm
    · rw [sub_eq_zero.mp hp] at hn
      linarith
    have hn' : n = -1 := by linarith
    rw [hn'] at hn
    exact ⟨ht, hn', by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    constructor <;> ring

/-- §3. The inward points form a subset of the boundary critical points.
Projection is injective on the collar zeros even if several collar indices are negative. -/
theorem collar_index_sum_le {Y : Type*} (zeros : Finset (Y × ℝ)) (critical : Finset Y)
    (t n : Y → ℝ) (index : Y × ℝ → ℤ)
    (hunit : ∀ y, t y ^ 2 + n y ^ 2 = 1)
    (hzeros : ∀ z ∈ zeros, (1 - z.2) * t z.1 = 0 ∧ (1 - z.2) * n z.1 + z.2 = 0)
    (hinward : ∀ y, t y = 0 → n y = -1 → y ∈ critical)
    (hsimple : ∀ z ∈ zeros, index z = 1 ∨ index z = -1) :
    ∑ z ∈ zeros, index z ≤ (critical.card : ℤ) := by
  have hmid (z : Y × ℝ) (hz : z ∈ zeros) :=
    (collar_zero_iff (hunit z.1)).mp (hzeros z hz)
  have hcard : zeros.card ≤ critical.card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro z hz
      exact hinward z.1 (hmid z hz).1 (hmid z hz).2.1
    · intro z hz w hw h
      exact Prod.ext h ((hmid z hz).2.2.trans (hmid w hw).2.2.symm)
  calc
    ∑ z ∈ zeros, index z ≤ ∑ _z ∈ zeros, (1 : ℤ) :=
      Finset.sum_le_sum fun z hz => by rcases hsimple z hz with h | h <;> omega
    _ = (zeros.card : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := Int.ofNat_le.mpr hcard

/-- §3 for one regular cut. The first Euler identity applies to the
compact pieces used for gluing, the second to the compact superlevel itself.
Each interior saddle has index `-1`. -/
theorem saddle_count_at_cut
    {g₀ b saddles vertices circles components gBefore gAfter bBefore bAfter
      pieces genus outer : ℕ} {χ collarIndex : ℤ}
    (hpieces : vertices ≤ b)
    (hboundary : bBefore = bAfter + 2 * circles)
    (hglue : 2 * (vertices : ℤ) - 2 * gBefore - bBefore =
      2 * (components : ℤ) - 2 * gAfter - bAfter)
    (hgenus : gAfter ≤ g₀)
    (houter : outer ≤ b) (hgenusCut : genus ≤ g₀)
    (heuler : χ = 2 * (pieces : ℤ) - 2 * genus - circles - outer)
    (hcollar : collarIndex ≤ (b : ℤ))
    (hindex : χ = collarIndex - (saddles : ℤ)) :
    χ ≥ -3 * (g₀ : ℤ) - 2 * b ∧ saddles ≤ 3 * g₀ + 3 * b := by
  have hrank := cycle_rank_le_genus_of_gluing hboundary hglue hgenus
  omega

/-- Exhaustion in §3. An arbitrarily small regular threshold captures each
finite sample. The entire positive set need not be known finite in advance. -/
theorem finite_ncard_le_of_superlevels {X : Type*} (s : Set X) (u : X → ℝ) (k : ℕ)
    (hcuts : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t ≤ ε ∧
      {x ∈ s | t ≤ u x}.Finite ∧ {x ∈ s | t ≤ u x}.ncard ≤ k) :
    {x ∈ s | 0 < u x}.Finite ∧ {x ∈ s | 0 < u x}.ncard ≤ k := by
  have bound (a : Set X) (ha : a ⊆ {x ∈ s | 0 < u x}) (hf : a.Finite) :
      a.ncard ≤ k := by
    rcases a.eq_empty_or_nonempty with h | h
    · rw [h, Set.ncard_empty]
      exact Nat.zero_le _
    obtain ⟨p, hp, hmin⟩ := Set.exists_min_image a u hf h
    obtain ⟨t, _, ht, hfin, hk⟩ := hcuts (u p) (ha hp).2
    have hsub : a ⊆ {x ∈ s | t ≤ u x} :=
      fun x hx => ⟨(ha hx).1, ht.trans (hmin x hx)⟩
    exact le_trans (Set.ncard_le_ncard hsub hfin) hk
  have hf : {x ∈ s | 0 < u x}.Finite := by
    by_contra hinf
    obtain ⟨a, ha, haf, hac⟩ := Set.Infinite.exists_subset_ncard_eq hinf (k + 1)
    have := bound a ha haf
    omega
  exact ⟨hf, bound _ (Set.Subset.refl _) hf⟩

/-- §3. For either sign, use the Euler and index data on arbitrarily
small regular cuts. The type `Y` indexes points of the original boundary Γ.
Rounding must leave every collar zero over this part of the boundary. No
connectedness, finite ends, or prior finiteness of the tangency set is needed. -/
theorem saddle_count_of_regular_cuts {X Y : Type*} (s : Set X) (height : X → ℝ)
    (g₀ : ℕ) (critical : Finset Y) (hzero : ∀ x ∈ s, height x ≠ 0)
    (hcuts : ∀ u : X → ℝ, (u = height ∨ u = fun x => -height x) →
      ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t ≤ ε ∧ {x ∈ s | t ≤ u x}.Finite ∧
        ∃ (vertices circles components gBefore gAfter bBefore bAfter pieces genus outer : ℕ)
          (χ : ℤ) (zeros : Finset (Y × ℝ)) (T N : Y → ℝ) (index : Y × ℝ → ℤ),
          vertices ≤ critical.card ∧ bBefore = bAfter + 2 * circles ∧
          2 * (vertices : ℤ) - 2 * gBefore - bBefore =
            2 * (components : ℤ) - 2 * gAfter - bAfter ∧
          gAfter ≤ g₀ ∧ outer ≤ critical.card ∧ genus ≤ g₀ ∧
          χ = 2 * (pieces : ℤ) - 2 * genus - circles - outer ∧
          (∀ y, T y ^ 2 + N y ^ 2 = 1) ∧
          (∀ z ∈ zeros, (1 - z.2) * T z.1 = 0 ∧ (1 - z.2) * N z.1 + z.2 = 0) ∧
          (∀ y, T y = 0 → N y = -1 → y ∈ critical) ∧
          (∀ z ∈ zeros, index z = 1 ∨ index z = -1) ∧
          χ = (∑ z ∈ zeros, index z) - ({x ∈ s | t ≤ u x}.ncard : ℤ)) :
    s.Finite ∧ s.ncard ≤ 6 * g₀ + 6 * critical.card := by
  have side (u : X → ℝ) (hu : u = height ∨ u = fun x => -height x) :
      {x ∈ s | 0 < u x}.Finite ∧ {x ∈ s | 0 < u x}.ncard ≤ 3 * g₀ + 3 * critical.card := by
    apply finite_ncard_le_of_superlevels
    intro ε hε
    obtain ⟨t, ht, hte, hf, _, _, _, _, _, _, _, _, _, _, _, zeros, T, N, index,
      hv, hb, hg, h₁, ho, h₂, he, hunit, hz, hin, hs, hi⟩ := hcuts u hu ε hε
    have hc := collar_index_sum_le zeros critical T N index hunit hz hin hs
    exact ⟨t, ht, hte, hf, (saddle_count_at_cut hv hb hg h₁ ho h₂ he hc hi).2⟩
  obtain ⟨hp, hpc⟩ := side height (Or.inl rfl)
  obtain ⟨hn, hnc⟩ := side (fun x => -height x) (Or.inr rfl)
  have cover : s ⊆ {x ∈ s | 0 < height x} ∪ {x ∈ s | 0 < -height x} := by
    intro x hx
    rcases (hzero x hx).lt_or_gt with h | h
    · exact Or.inr ⟨hx, neg_pos.mpr h⟩
    · exact Or.inl ⟨hx, h⟩
  refine ⟨(hp.union hn).subset cover, ?_⟩
  calc
    s.ncard ≤ _ := Set.ncard_le_ncard cover (hp.union hn)
    _ ≤ _ := Set.ncard_union_le _ _
    _ ≤ _ := (Nat.add_le_add hpc hnc).trans (by omega)

section Jacobian

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℝ

/-- §3. A nonsingular symmetric two-dimensional Hessian with vanishing
elliptic trace is indefinite. The contraction is written in an orthonormal frame. -/
theorem det_neg_of_elliptic_trace_zero (P H : Mat₂)
    (hdiag₀ : 0 < P 0 0) (hdiag₁ : 0 < P 1 1) (hdet : 0 < P.det)
    (hsymP : P 1 0 = P 0 1) (hsymH : H 1 0 = H 0 1)
    (htrace : P 0 0 * H 0 0 + P 0 1 * H 0 1 + P 1 0 * H 1 0 + P 1 1 * H 1 1 = 0)
    (hregular : H.det ≠ 0) : H.det < 0 := by
  have hid : P 0 0 * P 1 1 * H.det =
      -(P 0 0 * H 0 0 + P 0 1 * H 0 1) ^ 2 - P.det * H 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hsymH, hsymP]
    rw [hsymH, hsymP] at htrace
    linarith only [congrArg (fun z => z * (P 0 0 * H 0 0)) htrace]
  refine lt_of_le_of_ne ?_ hregular
  apply nonpos_of_mul_nonpos_right _ (mul_pos hdiag₀ hdiag₁)
  rw [hid]
  exact sub_nonpos.mpr ((neg_nonpos.mpr (sq_nonneg _)).trans
    (mul_nonneg hdet.le (sq_nonneg _)))

private theorem cross_term_le (x y c : ℝ) (hc : 0 < c) :
    x * y ≤ c / 2 * x ^ 2 + (1 / (2 * c)) * y ^ 2 := by
  have h := div_nonneg (sq_nonneg (c * x - y)) (show 0 ≤ 2 * c by linarith)
  have hid : (c * x - y) ^ 2 / (2 * c) =
      c / 2 * x ^ 2 + (1 / (2 * c)) * y ^ 2 - x * y := by
    field_simp
    ring
  exact sub_nonneg.mp (hid ▸ h)

/-- §3. The mixed terms of a two-dimensional determinant can be absorbed
at an arbitrarily small cost in the squared norm of the second fundamental form. -/
theorem det_add_le_of_pos (A D : Mat₂) {c : ℝ} (hc : 0 < c) :
    (D + A).det ≤ A.det + c / 2 * (∑ i, ∑ j, A i j ^ 2) +
      (1 / 2 + 1 / (2 * c)) * (∑ i, ∑ j, D i j ^ 2) := by
  simp only [Matrix.det_fin_two, Matrix.add_apply, Fin.sum_univ_two]
  linarith only [cross_term_le (A 0 0) (D 1 1) c hc,
    cross_term_le (A 1 1) (D 0 0) c hc,
    cross_term_le (A 0 1) (-D 1 0) c hc,
    cross_term_le (A 1 0) (-D 0 1) c hc,
    sq_nonneg (D 0 0 - D 1 1), sq_nonneg (D 0 1 + D 1 0)]

/-- §3. In orthonormal frames `B = Dₓ E`, `C = Dξ E` and `A = dn`.
The input `hcurv` is the inequality from `det` at §2. The other geometric
inputs give a lower determinant bound for `C` and bound the squared norm of
`C⁻¹ B`. The output constants are uniform in the three matrices. -/
theorem jacobian_lower_bound (A B C : Mat₂) {c m K M : ℝ}
    (hc : 0 < c) (hm : 0 < m)
    (hcurv : A.det ≤ K - c * (∑ i, ∑ j, A i j ^ 2))
    (hangular : m ≤ |C.det|) (hposition : (∑ i, ∑ j, (C⁻¹ * B) i j ^ 2) ≤ M) :
    m * c / 2 * (∑ i, ∑ j, A i j ^ 2) - m * (K + (1 / 2 + 1 / (2 * c)) * M) ≤
      |(B + C * A).det| := by
  have hu : IsUnit C.det := isUnit_iff_ne_zero.mpr (abs_pos.mp (hm.trans_le hangular))
  have hfac : B + C * A = C * (C⁻¹ * B + A) := by
    rw [Matrix.mul_add, Matrix.mul_nonsing_inv_cancel_left C B hu]
  have hcoeff : (0 : ℝ) ≤ 1 / 2 + 1 / (2 * c) :=
    add_nonneg (by norm_num) (one_div_nonneg.mpr (by linarith))
  have hsum : c / 2 * (∑ i, ∑ j, A i j ^ 2) - (K + (1 / 2 + 1 / (2 * c)) * M) ≤
      |(C⁻¹ * B + A).det| := by
    apply le_trans _ (neg_le_abs _)
    linarith only [hcurv, det_add_le_of_pos A (C⁻¹ * B) hc,
      mul_le_mul_of_nonneg_left hposition hcoeff]
  rw [hfac, Matrix.det_mul, abs_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right hangular (abs_nonneg _))
  convert mul_le_mul_of_nonneg_left hsum hm.le using 1
  ring

end Jacobian

end RemovableSingularityLean.FiniteGenus

end
