/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.WeightMargin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import RemovableSingularityLean.LocalGeometry.LogGapGeometricField
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weighted tilt and curvature difference on a compact interior set

§4. The sign in the curvature
difference can jump when the two normals are perpendicular. Compact
boundedness suffices for the iteration. For H = h + τ with h nonnegative,
only strict positivity and continuity of H enter the proof. Neither the
height shift nor the compact bounds occur in the final constant.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory LocalGeometry RemovalCriteria
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

variable {C A B θ η : ℝ} {S : Set E3} {H f D : E3 → ℝ}

/-- After θ and the dyadic cutoff have been fixed, L can be taken
to be log R*. The higher integrability threshold enters as η₀. -/
theorem weight_choose_exponents {θ₀ : ℝ} (hC : 0 ≤ C) (hθ₀ : 0 < θ₀) :
    ∃ θ ∈ Ioo 0 θ₀, (1 + C) * θ ≤ 1 / 16 ∧
      ∀ {η₀ L : ℝ}, 0 < η₀ → 0 < L →
        ∃ η ∈ Ioo 0 η₀, η < 1 ∧ η * L ≤ 1 := by
  obtain ⟨θ,hθ,hsmall⟩ := weight_choose_theta hC hθ₀
  refine ⟨θ,hθ,hsmall,?_⟩
  intro η₀ L hη₀ hL
  obtain ⟨η,hη,h⟩ := exists_between (by positivity : 0 < min η₀ (min 1 (1 / L)))
  obtain ⟨ha,hb,hc⟩ := show η < η₀ ∧ η < 1 ∧ η < 1 / L by
    simpa only [lt_min_iff] using h
  exact ⟨η,⟨hη,ha⟩,hb,((lt_div_iff₀ hL).mp hc).le⟩

/-- Two equivalent ways to write the tilt integrand. -/
theorem weight_tilt_density {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (p η : ℝ) :
    u ^ (-p) * (v / u) ^ (2 + η) = u ^ (-(p + η) - 2) * v ^ (2 + η) := by
  rw [Real.div_rpow hv hu.le,div_eq_mul_inv,← Real.rpow_neg hu.le,
    mul_left_comm,← Real.rpow_add hu,show -p + -(2 + η) = -(p + η) - 2 by ring,mul_comm]

/-- A bounded reference shape gives the required local bound on D
without any continuity across a tie in the sign choice. -/
theorem weight_defect_local_bound (hs : embedded_surface S) {L : ℝ}
    (hD : ∀ y ∈ S, |D y| ≤ gapBaseCurvature S y + L) :
    ∀ Z : Set E3, IsCompact Z → Z ⊆ S → ∃ d : ℝ, ∀ y ∈ Z, |D y| ≤ d := by
  intro Z hk hz
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuousOn ((continuousOn_gapBaseCurvature hs).mono hz)
  exact ⟨b + L,fun y hy => (hD y (hz hy)).trans
    (add_le_add_left ((le_abs_self _).trans (hb y hy)) _)⟩

private theorem weight_density_bound (p : ℝ) (hη : 0 < η)
    (hH : ∀ y ∈ S, 0 < H y) (hc : ContinuousOn H S) (hf : ContinuousOn f S)
    (hD : ∀ Z : Set E3, IsCompact Z → Z ⊆ S → ∃ d : ℝ, ∀ y ∈ Z, |D y| ≤ d)
    (Z : Set E3) (hk : IsCompact Z) (hz : Z ⊆ S) :
    ∃ L : ℝ, ∀ y ∈ Z,
      H y ^ (-p) * (f y / H y) ^ (2 + η) + H y ^ (-(p + η)) * D y ^ 2 ≤ L := by
  obtain ⟨d,hd⟩ := hD Z hk hz
  have hn := fun y hy => (hH y hy).ne'
  have h : ContinuousOn (fun y =>
      H y ^ (-p) * (f y / H y) ^ (2 + η) + H y ^ (-(p + η)) * d ^ 2) S :=
    ((hc.rpow_const (fun y hy => Or.inl (hn y hy))).mul
      ((hf.div hc hn).rpow_const (fun _ _ => Or.inr (by positivity)))).add
        ((hc.rpow_const (fun y hy => Or.inl (hn y hy))).mul continuousOn_const)
  obtain ⟨L,hL⟩ := hk.exists_bound_of_continuousOn (h.mono hz)
  refine ⟨L,fun y hy => le_trans ?_ ((le_abs_self _).trans (hL y hy))⟩
  have hd' := pow_le_pow_left₀ (abs_nonneg _) (hd y hy) 2
  rw [sq_abs] at hd'
  exact add_le_add_right (mul_le_mul_of_nonneg_left hd'
    (Real.rpow_nonneg (hH y (hz hy)).le _)) _

/-- Direct and reverse estimates imply the tilt and curvature difference
part of the weighted moment. A fixed positive margin gives a common
constant for all compact sets and open windows with that margin. -/
theorem weight_tilt_defect_width (p : ℝ) (hη : 0 < η)
    (hC : 0 ≤ C) (hA : 0 < A) (hB : 0 ≤ B) (hsmall : (1 + C) * θ ≤ 1 / 16)
    {t : ℝ} (ht : 0 < t) :
    ∃ L : ℝ, 0 < L ∧ ∀ {K U : Set E3}, IsCompact K → IsOpen U → cthickening t K ⊆ U →
      ∀ {S Ω : Set E3} {H f D : E3 → ℝ},
      let I := fun y => H y ^ (-p) * (f y / H y) ^ (2 + η)
      let Q := fun y => H y ^ (-(p + η)) * D y ^ 2
      let K₄ := fun y => H y ^ (-(p + η) - 2) * f y ^ 4
      let M := ∫⁻ y in S ∩ Ω, E (H y ^ (-p)) ∂μ
      embedded_surface S → proper_in S Ω → U ⊆ Ω → (∀ y ∈ S, 0 < H y) →
      ContinuousOn H S → ContinuousOn f S →
      (∀ Z : Set E3, IsCompact Z → Z ⊆ S → ∃ d : ℝ, ∀ y ∈ Z, |D y| ≤ d) →
      (∀ {V W : Set E3} {r : ℝ}, IsOpen V → IsOpen W →
        IsCompact (closure V) → IsCompact (closure W) → closure W ⊆ U →
        r ∈ Ioc (0 : ℝ) 1 → cthickening r V ⊆ W →
        (∫⁻ y in S ∩ V, E (I y + Q y) ∂μ) ≤
          E C * (∫⁻ y in S ∩ W, E (K₄ y) ∂μ) +
          E θ * (∫⁻ y in S ∩ W, E (I y) ∂μ) + E (A / r ^ 3) * M ∧
        (∫⁻ y in S ∩ V, E (K₄ y) ∂μ) ≤
          E θ * (∫⁻ y in S ∩ W, E (I y + Q y) ∂μ) + E (B / r ^ 3) * M) →
      (∫⁻ y in S ∩ K, E (I y + Q y) ∂μ) ≤ E L * M := by
  obtain ⟨hR,hiter⟩ := weight_margin_iteration_width hC hA.le hB hsmall ht
  let R := min (t / 16) 1
  have hr : 0 < R := hR.1
  refine ⟨2 * (C * B + A) / R ^ 3,by positivity,?_⟩
  intro K U hk _ hku
  obtain ⟨_,h⟩ := hiter hk hku
  intro S Ω H f D I Q K₄ M hs hp hu hH hc hf hD hest
  exact h (I := I) (J := fun y => I y + Q y) (T := K₄) hs hp hu
    (weight_density_bound p hη hH hc hf hD)
    (fun y hy => le_add_of_nonneg_right
      (mul_nonneg (Real.rpow_nonneg (hH y hy).le _) (sq_nonneg _))) hest
/-- For a fixed compact subset of an open window, choose its margin
before applying the uniform estimate. -/
theorem weight_tilt_defect (p : ℝ) (hη : 0 < η)
    (hC : 0 ≤ C) (hA : 0 < A) (hB : 0 ≤ B) (hsmall : (1 + C) * θ ≤ 1 / 16)
    {K U : Set E3} (hk : IsCompact K) (ho : IsOpen U) (hku : K ⊆ U) :
    ∃ L : ℝ, 0 < L ∧ ∀ {S Ω : Set E3} {H f D : E3 → ℝ},
      let I := fun y => H y ^ (-p) * (f y / H y) ^ (2 + η)
      let Q := fun y => H y ^ (-(p + η)) * D y ^ 2
      let K₄ := fun y => H y ^ (-(p + η) - 2) * f y ^ 4
      let M := ∫⁻ y in S ∩ Ω, E (H y ^ (-p)) ∂μ
      embedded_surface S → proper_in S Ω → U ⊆ Ω → (∀ y ∈ S, 0 < H y) →
      ContinuousOn H S → ContinuousOn f S →
      (∀ Z : Set E3, IsCompact Z → Z ⊆ S → ∃ d : ℝ, ∀ y ∈ Z, |D y| ≤ d) →
      (∀ {V W : Set E3} {r : ℝ}, IsOpen V → IsOpen W →
        IsCompact (closure V) → IsCompact (closure W) → closure W ⊆ U →
        r ∈ Ioc (0 : ℝ) 1 → cthickening r V ⊆ W →
        (∫⁻ y in S ∩ V, E (I y + Q y) ∂μ) ≤
          E C * (∫⁻ y in S ∩ W, E (K₄ y) ∂μ) +
          E θ * (∫⁻ y in S ∩ W, E (I y) ∂μ) + E (A / r ^ 3) * M ∧
        (∫⁻ y in S ∩ V, E (K₄ y) ∂μ) ≤
          E θ * (∫⁻ y in S ∩ W, E (I y + Q y) ∂μ) + E (B / r ^ 3) * M) →
      (∫⁻ y in S ∩ K, E (I y + Q y) ∂μ) ≤ E L * M := by
  obtain ⟨t,ht,htU⟩ := hk.exists_cthickening_subset_open ho hku
  obtain ⟨L,hL,h⟩ := weight_tilt_defect_width p hη hC hA hB hsmall ht
  exact ⟨L,hL,h hk ho htU⟩

end RemovableSingularityLean.OneSidedCurvature
